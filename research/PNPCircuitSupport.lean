import Mathlib

/-!
Supporting lemmas for the exact fan-in-two gate-list model in
reductions/ComplexityTheory.P_ne_NP.R3.lean.
This file formalizes standard circuit dependency and counting arguments.
It does not assert the open superlinear gap-MCSP lower bound or P versus NP.
The hardness-magnification context is Oliveira, Pich and Santhanam (2021),
https://theoryofcomputing.org/articles/v017a011/ .
Formalization by HelpfulEngineer with Codex.
-/

namespace PNPCircuitSupport

abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
abbrev Circuit := List Gate × ℕ

def run (c : Circuit) (x : List Bool) : Bool :=
  (c.1.foldl (fun w g =>
    w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x)[c.2]?.getD false

-- Read gates backwards, replacing a live output wire by its two operands.
def pull (i : ℕ) (g : Gate) (s : Finset ℕ) : Finset ℕ :=
  if i ∈ s then insert g.2.1 (insert g.2.2 (s.erase i)) else s

def trace (n : ℕ) : List Gate → Finset ℕ → Finset ℕ
  | [], s => s.filter (fun i => i < n)
  | g :: gs, s => trace n gs (pull (n + gs.length) g s)

def revWires : List Gate → List Bool → List Bool
  | [], x => x
  | g :: gs, x =>
      let w := revWires gs x
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

lemma length_revWires (gs : List Gate) (x : List Bool) :
    (revWires gs x).length = x.length + gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [revWires, ih, Nat.add_assoc]

lemma card_pull (i : ℕ) (g : Gate) (s : Finset ℕ) :
    (pull i g s).card ≤ s.card + 1 := by
  unfold pull
  split_ifs with hi
  · have h₁ := Finset.card_insert_le g.2.1 (insert g.2.2 (s.erase i))
    have h₂ := Finset.card_insert_le g.2.2 (s.erase i)
    have h₃ := Finset.card_erase_add_one hi
    omega
  · omega

lemma card_trace (n : ℕ) (gs : List Gate) (s : Finset ℕ) :
    (trace n gs s).card ≤ s.card + gs.length := by
  induction gs generalizing s with
  | nil => simpa [trace] using Finset.card_filter_le s (fun i => i < n)
  | cons g gs ih =>
      have h₁ := ih (pull (n + gs.length) g s)
      have h₂ := card_pull (n + gs.length) g s
      simp only [trace, List.length_cons]
      omega

lemma mem_trace_lt {n : ℕ} {gs : List Gate} {s : Finset ℕ} {i : ℕ}
    (hi : i ∈ trace n gs s) : i < n := by
  induction gs generalizing s with
  | nil => exact (Finset.mem_filter.mp hi).2
  | cons g gs ih => exact ih hi

lemma read_append (x : List Bool) (b : Bool) (i : ℕ) :
    (x ++ [b])[i]?.getD false = if i = x.length then b else x[i]?.getD false := by
  by_cases hi : i < x.length
  · rw [List.getElem?_append_left hi, if_neg (by omega)]
  · rw [List.getElem?_append_right (by omega)]
    by_cases he : i = x.length
    · subst i; simp
    · have hg : x.length < i := by omega
      have hn : ([b] : List Bool)[i - x.length]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [he, hn, List.getElem?_eq_none (by omega : x.length ≤ i)]

lemma trace_sound {n : ℕ} (gs : List Gate) (s : Finset ℕ)
    (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (h : ∀ i ∈ trace n gs s, x[i]?.getD false = y[i]?.getD false) :
    ∀ i ∈ s, (revWires gs x)[i]?.getD false = (revWires gs y)[i]?.getD false := by
  induction gs generalizing s with
  | nil =>
      intro i hi
      by_cases hn : i < n
      · exact h i (Finset.mem_filter.mpr ⟨hi,hn⟩)
      · simp [revWires, List.getElem?_eq_none (by omega : x.length ≤ i),
          List.getElem?_eq_none (by omega : y.length ≤ i)]
  | cons g gs ih =>
      have old := ih (pull (n + gs.length) g s) h
      intro i hi
      simp only [revWires, read_append, length_revWires, hx, hy]
      by_cases he : i = n + gs.length
      · have hm : n + gs.length ∈ s := he ▸ hi
        rw [if_pos he, if_pos he]
        rw [old g.2.1 (by simp [pull,hm]), old g.2.2 (by simp [pull,hm])]
      · rw [if_neg he, if_neg he]
        exact old i (by
          by_cases hm : n + gs.length ∈ s
          · simp [pull,hm,hi,he]
          · simpa [pull,hm] using hi)

lemma revWires_reverse (gs : List Gate) (x : List Bool) :
    revWires gs.reverse x = gs.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x := by
  have h (rs : List Gate) : revWires rs x = rs.foldr (fun g w =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x := by
    induction rs with
    | nil => rfl
    | cons g rs ih => simp [revWires,ih]
  rw [h, List.foldr_reverse]

/-- At most g+1 original input positions determine the output of a g-gate circuit.
No validity premise is needed: out-of-range wires read false in the target model. -/
theorem small_support (n : ℕ) (c : Circuit) :
    ∃ s : Finset ℕ, (∀ i ∈ s, i < n) ∧ s.card ≤ c.1.length + 1 ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ s, x[i]?.getD false = y[i]?.getD false) → run c x = run c y := by
  let s := trace n c.1.reverse {c.2}
  refine ⟨s, fun _ hi => mem_trace_lt hi, ?_, ?_⟩
  · have h := card_trace n c.1.reverse {c.2}
    simpa [s, Nat.add_comm] using h
  · intro x y hx hy h
    have eq := trace_sound c.1.reverse {c.2} x y hx hy h c.2 (by simp)
    simpa [revWires_reverse, run] using eq


/-- Every nonempty output fiber contains a large subcube of inputs. -/
theorem fiber_lower_bound (n : ℕ) (c : Circuit) (a : Fin n → Bool) :
    2 ^ (n - (c.1.length + 1)) ≤
      ((Finset.univ : Finset (Fin n → Bool)).filter
        (fun x => run c (List.ofFn x) = run c (List.ofFn a))).card := by
  classical
  obtain ⟨s,hs,hcard,sound⟩ := small_support n c
  have hsub : s ⊆ Finset.range n := fun i hi => Finset.mem_range.mpr (hs i hi)
  let free := Finset.range n \ s
  let fill (t : Finset ℕ) : Fin n → Bool :=
    fun i => if i.val ∈ s then a i else decide (i.val ∈ t)
  have same (t : Finset ℕ) : run c (List.ofFn (fill t)) = run c (List.ofFn a) := by
    apply sound _ _ (by simp) (by simp)
    intro i hi
    have hin := hs i hi
    simp [hin, fill, hi]
  have contains (t u : Finset ℕ) (ht : t ∈ free.powerset)
      (he : fill t = fill u) {i : ℕ} (hi : i ∈ t) : i ∈ u := by
    have hh := (Finset.mem_powerset.mp ht) hi
    obtain ⟨hin,hnot⟩ := Finset.mem_sdiff.mp hh
    have hin := Finset.mem_range.mp hin
    have e := congrFun he ⟨i,hin⟩
    simpa [fill,hnot,hi] using e.symm
  have inj : Set.InjOn fill (free.powerset : Set (Finset ℕ)) := by
    intro t ht u hu he
    exact Finset.ext fun i => ⟨contains t u ht he, contains u t hu he.symm⟩
  have subset : free.powerset.image fill ⊆
      (Finset.univ : Finset (Fin n → Bool)).filter
        (fun x => run c (List.ofFn x) = run c (List.ofFn a)) := by
    intro f hf
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hf
    simp [same]
  calc
    2 ^ (n - (c.1.length + 1)) ≤ 2 ^ (n - s.card) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ = free.powerset.card := by
      simp [free, Finset.card_powerset, Finset.card_sdiff_of_subset hsub]
    _ = (free.powerset.image fill).card := (Finset.card_image_iff.mpr inj).symm
    _ ≤ _ := Finset.card_le_card subset

/-- A property with a small accepting set cannot have a small accepting circuit. -/
theorem gates_lower_bound_of_card (n k : ℕ) (c : Circuit)
    (a : Fin n → Bool) (target : Finset (Fin n → Bool))
    (cover : ∀ x, run c (List.ofFn x) = run c (List.ofFn a) → x ∈ target)
    (small : target.card < 2 ^ k) : n ≤ c.1.length + k := by
  have count := (fiber_lower_bound n c a).trans
    (Finset.card_le_card (show ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun x => run c (List.ofFn x) = run c (List.ofFn a))) ⊆ target from by
        intro x hx
        exact cover x (Finset.mem_filter.mp hx).2))
  have hpow : 2 ^ (n - (c.1.length + 1)) < 2 ^ k := count.trans_lt small
  have hexp : n - (c.1.length + 1) < k :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega


-- These three definitions reproduce the local definitions in R3.H3.
def valid (n : ℕ) (c : Circuit) : Prop :=
  c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
    let g := c.1[i]
    g.2.1 < n+i ∧ g.2.2 < n+i

def small (n bound : ℕ) (table : List Bool) : Prop :=
  ∃ c : Circuit, valid n c ∧ c.1.length ≤ bound ∧
    ∀ x : List Bool, x.length = n →
      run c x = (table[x.foldl (fun a b => 2*a + cond b 1 0) 0]?).getD false

noncomputable def smallTables (n bound : ℕ) : Finset (Fin (2^n) → Bool) := by
  classical
  exact Finset.univ.filter (fun x => small n bound (List.ofFn x))

private lemma run_zero (n : ℕ) (x : List Bool) (hx : x.length = n) :
    run ([(fun (_ _ : Bool) => false, 0, 0)], n) x = false := by
  simp [run, hx]

lemma zero_small {n bound : ℕ} (hn : 0 < n) (hb : 1 ≤ bound) :
    small n bound (List.replicate (2^n) false) := by
  refine ⟨([(fun (_ _ : Bool) => false, 0, 0)], n), ?_, by simpa using hb, ?_⟩
  · constructor
    · simp
    · intro i hi
      have hi0 : i = 0 := by simpa using Nat.lt_one_iff.mp hi
      subst i
      simpa using And.intro hn hn
  · intro x hx
    rw [run_zero n x hx]
    simp

/-- A necessary counting inequality for every solver of the exact R3 gap promise.
The outer circuit receives all 2^n truth-table bits as its input. -/
theorem gap_counting_bound {n low high : ℕ} (hn : 0 < n) (hlow : 1 ≤ low)
    (c : Circuit)
    (promise : ∀ table : List Bool, table.length = 2^n →
      (small n low table → run c table = true) ∧
      (¬ small n high table → run c table = false)) :
    2 ^ (2^n - (c.1.length + 1)) ≤ (smallTables n high).card := by
  classical
  let a : Fin (2^n) → Bool := fun _ => false
  have accept : run c (List.ofFn a) = true := by
    apply (promise _ (by simp)).1
    simpa [a] using zero_small hn hlow
  have subset : ((Finset.univ : Finset (Fin (2^n) → Bool)).filter
      (fun x => run c (List.ofFn x) = run c (List.ofFn a))) ⊆ smallTables n high := by
    intro x hx
    have eq := (Finset.mem_filter.mp hx).2
    have hs : small n high (List.ofFn x) := by
      by_contra h
      have reject := (promise (List.ofFn x) (by simp)).2 h
      rw [accept,reject] at eq
      cases eq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
  exact (fiber_lower_bound (2^n) c a).trans (Finset.card_le_card subset)

/-- Combining a representation count with the dependency bound yields a gate lower bound. -/
theorem gap_gates_lower_bound {n low high k : ℕ} (hn : 0 < n) (hlow : 1 ≤ low)
    (c : Circuit)
    (promise : ∀ table : List Bool, table.length = 2^n →
      (small n low table → run c table = true) ∧
      (¬ small n high table → run c table = false))
    (count : (smallTables n high).card < 2^k) :
    2^n ≤ c.1.length + k := by
  have hpow := (gap_counting_bound hn hlow c promise).trans_lt count
  have hexp : 2^n - (c.1.length + 1) < k :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega


-- A big-endian n-bit address for each index below 2^n.
def address : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, j => address n (j/2) ++ [decide (j%2=1)]

def index (x : List Bool) : ℕ := x.foldl (fun a b => 2*a + cond b 1 0) 0

lemma length_address (n j : ℕ) : (address n j).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [address,ih]

lemma index_append (x : List Bool) (b : Bool) :
    index (x ++ [b]) = 2 * index x + cond b 1 0 := by
  simp [index,List.foldl_append]

lemma index_address (n j : ℕ) (hj : j < 2^n) : index (address n j) = j := by
  induction n generalizing j with
  | zero =>
      have : j = 0 := by simpa using hj
      subst j
      rfl
  | succ n ih =>
      have hdiv : j/2 < 2^n := by rw [Nat.pow_succ] at hj; omega
      rw [address,index_append,ih _ hdiv]
      by_cases h : j%2=1 <;> simp [h] <;> omega

abbrev BoundedGate (n bound : ℕ) := (Bool → Bool → Bool) × Fin (n+bound) × Fin (n+bound)
abbrev Code (n bound : ℕ) :=
  Σ k : Fin (bound+1), (Fin k.val → BoundedGate n bound) × Fin (n+bound)

def decode {n bound : ℕ} (z : Code n bound) : Circuit :=
  (List.ofFn (fun i => ((z.2.1 i).1, (z.2.1 i).2.1.val, (z.2.1 i).2.2.val)), z.2.2.val)

lemma has_code {n bound : ℕ} (c : Circuit) (hc : valid n c) (hb : c.1.length ≤ bound) :
    ∃ z : Code n bound, decode z = c := by
  let k : Fin (bound+1) := ⟨c.1.length,by omega⟩
  let gates : Fin k.val → BoundedGate n bound := fun i =>
    ((c.1[i]).1,
      ⟨(c.1[i]).2.1,(hc.2 i.val i.isLt).1.trans_le (by omega)⟩,
      ⟨(c.1[i]).2.2,(hc.2 i.val i.isLt).2.trans_le (by omega)⟩)
  let out : Fin (n+bound) := ⟨c.2,hc.1.trans_le (by omega)⟩
  refine ⟨⟨k,gates,out⟩,?_⟩
  change (List.ofFn (fun i : Fin c.1.length => c.1[i]),c.2) = c
  simp

def table (n : ℕ) (c : Circuit) : Fin (2^n) → Bool :=
  fun i => run c (address n i.val)

lemma smallTables_subset_codes (n bound : ℕ) :
    smallTables n bound ⊆ (Finset.univ : Finset (Code n bound)).image
      (fun z => table n (decode z)) := by
  classical
  intro x hx
  obtain ⟨c,hc,hb,correct⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨z,hz⟩ := has_code c hc hb
  refine Finset.mem_image.mpr ⟨z,Finset.mem_univ _,?_⟩
  funext i
  rw [hz]
  have h := correct (address n i.val) (length_address n i.val)
  change run c (address n i.val) = x i
  change run c (address n i.val) = (List.ofFn x)[index (address n i.val)]?.getD false at h
  rw [index_address n i.val i.isLt] at h
  simpa using h

lemma card_boundedGate (n bound : ℕ) :
    Fintype.card (BoundedGate n bound) = 16 * (n+bound)^2 := by
  simp only [BoundedGate,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  ring

/-- An explicit finite count of possible small-circuit truth tables. -/
theorem smallTables_card_le {n bound : ℕ} (hn : 0 < n) :
    (smallTables n bound).card ≤
      (bound+1) * (16*(n+bound)^2)^bound * (n+bound) := by
  classical
  have base : 1 ≤ 16*(n+bound)^2 := by
    have h : 1 ≤ (n+bound)^2 := one_le_pow₀ (by omega)
    omega
  calc
    (smallTables n bound).card ≤
        ((Finset.univ : Finset (Code n bound)).image (fun z => table n (decode z))).card :=
      Finset.card_le_card (smallTables_subset_codes n bound)
    _ ≤ Fintype.card (Code n bound) := by
      simpa only [Finset.card_univ] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Code n bound)))
          (f := fun z => table n (decode z)))
    _ = ∑ i : Fin (bound+1), (16*(n+bound)^2)^i.val * (n+bound) := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.card_prod,Fintype.card_fun,card_boundedGate]
      simp only [Fintype.card_fin]
    _ ≤ ∑ _i : Fin (bound+1), (16*(n+bound)^2)^bound * (n+bound) := by
      apply Finset.sum_le_sum
      intro i _
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_right base (by omega)
    _ = (bound+1) * (16*(n+bound)^2)^bound * (n+bound) := by simp; ring


lemma code_count_le_pow {n bound : ℕ} (hn : 0 < n) :
    (bound+1) * (16*(n+bound)^2)^bound * (n+bound) ≤
      2 ^ ((bound+1)*(6+2*Nat.log 2 (n+bound))) := by
  let L := Nat.log 2 (n+bound) + 1
  have hsize : n+bound ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hlength : bound+1 ≤ 2^L := (show bound+1 ≤ n+bound by omega).trans hsize
  have hbase : 16*(n+bound)^2 ≤ 2^(4+2*L) := by
    calc
      16*(n+bound)^2 ≤ 16*(2^L)^2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hsize 2)
      _ = 2^4*(2^L)^2 := by norm_num
      _ = 2^(4+2*L) := by rw [← pow_mul,← pow_add]; congr 1; omega
  calc
    (bound+1) * (16*(n+bound)^2)^bound * (n+bound) ≤
        2^L * (2^(4+2*L))^bound * 2^L :=
      Nat.mul_le_mul (Nat.mul_le_mul hlength (Nat.pow_le_pow_left hbase bound)) hsize
    _ = 2^(L+(4+2*L)*bound+L) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ 2^((bound+1)*(6+2*Nat.log 2 (n+bound))) := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [L]
      nlinarith

lemma smallTables_card_lt_pow {n bound : ℕ} (hn : 0 < n) :
    (smallTables n bound).card <
      2 ^ ((bound+1)*(6+2*Nat.log 2 (n+bound))+1) := by
  apply ((smallTables_card_le hn).trans (code_count_le_pow hn)).trans_lt
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)

/-- A linear-minus-description-length gate lower bound for every exact R3 promise solver.
This is a supporting bound; it is below the superlinear bound required by R3.H3. -/
theorem gap_explicit_gate_lower_bound {n low high : ℕ} (hn : 0 < n) (hlow : 1 ≤ low)
    (c : Circuit)
    (promise : ∀ table : List Bool, table.length = 2^n →
      (small n low table → run c table = true) ∧
      (¬ small n high table → run c table = false)) :
    2^n ≤ c.1.length + ((high+1)*(6+2*Nat.log 2 (n+high))+1) :=
  gap_gates_lower_bound hn hlow c promise (smallTables_card_lt_pow hn)


/-- At the actual R3 parameters q=2, m=10, any solver needs at least 1,021,925 gates.
Its input is the full 1,048,576-bit truth table of a 20-input Boolean function.
YES means at most 5 gates; NO means more than 1024 gates. -/
theorem concrete_gate_floor (c : Circuit)
    (promise : ∀ table : List Bool, table.length = 2^20 →
      (small 20 5 table → run c table = true) ∧
      (¬ small 20 1024 table → run c table = false)) :
    1021925 ≤ c.1.length := by
  have h := gap_explicit_gate_lower_bound (by decide : 0 < 20) (by decide : 1 ≤ 5) c promise
  have hlog : Nat.log 2 (20+1024) = 10 := by decide +kernel
  norm_num [hlog] at h
  omega

end PNPCircuitSupport
