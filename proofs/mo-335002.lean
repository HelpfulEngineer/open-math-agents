import OMAStatements.S_mo_335002
import Mathlib

/-! The existing counterexample: the complete bipartite graph K3,3 and
triangular prism share their closed-neighborhood cards. Only the latter has triangles. -/

open OMA.S_mo_335002
private abbrev V := Bool × Fin 3

private def bip : SimpleGraph V where
  Adj a b := a.1 ≠ b.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private def prism : SimpleGraph V where
  Adj a b := (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)
  symm := ⟨by intros; tauto⟩
  loopless := ⟨by intro a; simp⟩

private def flipSide : V ≃ V := Equiv.prodCongr Equiv.boolNot (Equiv.refl _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335002.main) := by
  intro h
  have tri (a b c : V) : bip.Adj a b → bip.Adj b c → ¬ bip.Adj a c :=
    (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → ¬ a ≠ c) a.1 b.1 c.1
  have card (v : V) : insert v (prism.neighborSet v) =
      insert (flipSide v) (bip.neighborSet (flipSide v)) := by
    rcases v with ⟨a,i⟩
    ext w
    rcases w with ⟨b,j⟩
    cases a <;> cases b <;> simp [prism,bip,flipSide] <;> tauto
  have hs : stars bip = stars prism := by
    unfold stars
    simp_rw [card]
    let f := fun v => insert v (bip.neighborSet v)
    change Multiset.map f _ = Multiset.map (f ∘ flipSide) _
    rw [← Multiset.map_map]
    exact congrArg (Multiset.map f) (congrArg Finset.val (Finset.map_univ_equiv flipSide)).symm
  obtain ⟨e⟩ := h V bip prism tri hs
  exact tri (e.symm (false,0)) (e.symm (false,1)) (e.symm (false,2))
    (e.symm.map_adj_iff.mpr (by simp [prism]))
    (e.symm.map_adj_iff.mpr (by simp [prism]))
    (e.symm.map_adj_iff.mpr (by simp [prism]))
