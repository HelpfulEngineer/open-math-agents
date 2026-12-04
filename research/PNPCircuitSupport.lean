import Mathlib

/-!
Supporting lemmas for the exact fan-in-two gate-list model in
reductions/ComplexityTheory.P_ne_NP.R3.lean.
This file formalizes standard circuit dependency, counting, and point-edit arguments.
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


/-! Point edits and distance between the two sides of the circuit-size promise. -/

def wires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

lemma length_wires (gs : List Gate) (x : List Bool) :
    (wires gs x).length = x.length + gs.length := by
  simpa [revWires_reverse,wires] using length_revWires gs.reverse x

lemma wires_append (gs hs : List Gate) (x : List Bool) :
    wires (gs ++ hs) x = wires hs (wires gs x) := by simp [wires,List.foldl_append]

lemma read_wires_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (wires gs x)[i]?.getD false = x[i]?.getD false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      change (wires gs (x ++ [g.1 (x[g.2.1]?.getD false) (x[g.2.2]?.getD false)]))[i]?.getD false = _
      rw [ih _ (by simp; omega),List.getElem?_append_left hi]

lemma read_wires_prefix (gs hs : List Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + gs.length) :
    (wires (gs ++ hs) x)[i]?.getD false = (wires gs x)[i]?.getD false := by
  rw [wires_append]
  exact read_wires_input hs _ i (by simpa [length_wires] using hi)

lemma valid_append_gate {n : ℕ} (c : Circuit) (hc : valid n c)
    (f : Bool → Bool → Bool) (a b : ℕ)
    (ha : a < n+c.1.length) (hb : b < n+c.1.length) :
    valid n (c.1 ++ [(f,a,b)], n+c.1.length) := by
  constructor
  · simp
  · intro i hi
    by_cases h : i < c.1.length
    · simpa only [List.getElem_append_left h] using hc.2 i h
    · have he : i = c.1.length := by simp only [List.length_append,List.length_singleton] at hi; omega
      subst i
      simpa using And.intro ha hb

lemma run_append_gate (n : ℕ) (gs : List Gate) (f : Bool → Bool → Bool)
    (a b : ℕ) (x : List Bool) (hx : x.length = n) :
    run (gs ++ [(f,a,b)], n+gs.length) x =
      f ((wires gs x)[a]?.getD false) ((wires gs x)[b]?.getD false) := by
  change (wires (gs ++ [(f,a,b)]) x)[n+gs.length]?.getD false = _
  rw [wires_append]
  simp only [wires,List.foldl_cons,List.foldl_nil]
  rw [read_append]
  change (if n+gs.length = (wires gs x).length then _ else _) = _
  simp [length_wires,hx]

def literal (x : List Bool) (l : ℕ × Bool) : Bool := x[l.1]?.getD false == l.2

/-- A nonempty conjunction of k input literals needs k-1 gates. A polarity flag
lets the initial literal use its original wire, without spending a NOT gate. -/
lemma compile_tests {n : ℕ} (c : Circuit) (hc : valid n c)
    (first : ℕ × Bool) (hfirst : first.1 < n) (ls : List (ℕ × Bool)) :
    (∀ l ∈ ls, l.1 < n) →
    ∃ (tail : List Gate) (p : ℕ) (b : Bool),
      valid n (c.1 ++ tail,p) ∧ tail.length = ls.length ∧
      ∀ x : List Bool, x.length = n →
        ((wires (c.1 ++ tail) x)[p]?.getD false == b) =
          (literal x first && ls.all (literal x)) := by
  induction ls with
  | nil =>
      intro _
      refine ⟨[],first.1,first.2,⟨by simp; omega,by simpa using hc.2⟩,rfl,?_⟩
      intro x hx
      simp only [List.append_nil,List.all_nil,Bool.and_true,literal]
      rw [read_wires_input _ _ _ (by omega)]
  | cons l ls ih =>
      intro hl
      obtain ⟨tail,p,b,hv,hlen,spec⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      let f : Bool → Bool → Bool := fun u v => (u == b) && (v == l.2)
      let g : Gate := (f,p,l.1)
      have hb : l.1 < n + (c.1 ++ tail).length := by have := hl l (by simp); omega
      have validNew := valid_append_gate (c.1 ++ tail,p) hv f p l.1 hv.1 hb
      refine ⟨tail ++ [g],n+(c.1 ++ tail).length,true,?_,by simp [hlen],?_⟩
      · simpa [g,List.append_assoc] using validNew
      · intro x hx
        simp only [← List.append_assoc]
        change (run ((c.1 ++ tail) ++ [(f,p,l.1)],n+(c.1 ++ tail).length) x == true) = _
        have beqTrue (v : Bool) : (v == true) = v := by cases v <;> rfl
        rw [beqTrue]
        rw [run_append_gate n _ f p l.1 x hx]
        dsimp [f]
        rw [spec x hx,read_wires_input _ _ _ (by have := hl l (by simp); omega)]
        simp only [literal]
        ac_rfl


lemma all_coordinates_eq {n : ℕ} (x a : List Bool) (hx : x.length = n) (ha : a.length = n) :
    (List.range n).all (fun i => x[i]?.getD false == a[i]?.getD false) = decide (x = a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    apply List.ext_getElem (by omega)
    intro i hix hia
    have eq := h i (List.mem_range.mpr (by omega))
    simpa only [List.getElem?_eq_getElem hix,List.getElem?_eq_getElem hia,Option.getD_some] using eq
  · rintro rfl
    intro i _
    rfl

/-- Flipping the answer at one n-bit input costs exactly n additional gates. -/
theorem flip_point {n : ℕ} (hn : 0 < n) (c : Circuit) (hc : valid n c)
    (a : List Bool) (ha : a.length = n) :
    ∃ d : Circuit, valid n d ∧ d.1.length = c.1.length + n ∧
      ∀ x : List Bool, x.length = n →
        run d x = Bool.xor (run c x) (decide (x = a)) := by
  cases n with
  | zero => omega
  | succ m =>
      let ls := (List.range m).map (fun i => (i+1,a[i+1]?.getD false))
      have hl : ∀ l ∈ ls, l.1 < m+1 := by
        intro l h
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
        have := List.mem_range.mp hi
        omega
      obtain ⟨tail,p,b,hv,hlen,spec⟩ :=
        compile_tests c hc (0,a[0]?.getD false) (by omega) ls hl
      let gs := c.1 ++ tail
      let f : Bool → Bool → Bool := fun out v => Bool.xor out (v == b)
      let d : Circuit := (gs ++ [(f,c.2,p)],m+1+gs.length)
      have h_old : c.2 < m+1+gs.length := by
        have := hc.1
        dsimp [gs]
        simp only [List.length_append]
        omega
      have hd : valid (m+1) d := valid_append_gate (gs,p) hv f c.2 p h_old hv.1
      refine ⟨d,hd,?_,?_⟩
      · simp [d,gs,hlen,ls]
      · intro x hx
        change run (gs ++ [(f,c.2,p)],m+1+gs.length) x = _
        rw [run_append_gate (m+1) gs f c.2 p x hx]
        have hkeep : (wires gs x)[c.2]?.getD false = run c x :=
          read_wires_prefix c.1 tail x c.2 (by rw [hx]; exact hc.1)
        change Bool.xor ((wires gs x)[c.2]?.getD false)
          ((wires gs x)[p]?.getD false == b) = _
        rw [hkeep,spec x hx]
        have htests : (literal x (0,a[0]?.getD false) && ls.all (literal x)) =
            (List.range (m+1)).all (fun i => x[i]?.getD false == a[i]?.getD false) := by
          rw [List.range_succ_eq_map]
          simp [ls,literal,List.all_map,Function.comp_def,Nat.succ_eq_add_one]
        rw [htests,all_coordinates_eq x a hx ha]

lemma index_start (x : List Bool) (a : ℕ) :
    x.foldl (fun j b => 2*j + cond b 1 0) a = 2^x.length*a + index x := by
  induction x generalizing a with
  | nil => simp [index]
  | cons b xs ih =>
      have hb : index (b::xs) = 2^xs.length*(cond b 1 0) + index xs := by
        simpa only [index,List.foldl_cons,Nat.mul_zero,Nat.zero_add] using ih (cond b 1 0)
      simp only [List.foldl_cons,List.length_cons]
      rw [ih,hb,Nat.pow_succ]
      ring

lemma index_cons (b : Bool) (x : List Bool) :
    index (b::x) = 2^x.length*(cond b 1 0) + index x := by
  simpa only [index,List.foldl_cons,Nat.mul_zero,Nat.zero_add] using index_start x (cond b 1 0)

lemma index_lt (x : List Bool) : index x < 2^x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
      rw [index_cons,List.length_cons,Nat.pow_succ]
      cases b <;> simp only [Bool.cond_false,Bool.cond_true,Nat.mul_zero,Nat.mul_one,Nat.zero_add] <;> omega

lemma index_injective {x y : List Bool} (hlen : x.length = y.length) (he : index x = index y) : x = y := by
  induction x generalizing y with
  | nil => simpa using hlen.symm
  | cons b xs ih =>
      cases y with
      | nil => simp at hlen
      | cons c ys =>
          have ht : xs.length = ys.length := by simpa using hlen
          have hxl := index_lt xs
          have hyl := index_lt ys
          rw [index_cons,index_cons,ht] at he
          have bc : b = c := by
            cases b <;> cases c
            all_goals simp_all
            all_goals omega
          subst c
          exact congrArg (List.cons b) (ih ht (Nat.add_left_cancel he))


def edit (t : List Bool) (j : ℕ) : List Bool :=
  t.mapIdx (fun i b => if i = j then !b else b)

lemma length_edit (t : List Bool) (j : ℕ) : (edit t j).length = t.length := by simp [edit]

lemma read_edit (t : List Bool) (j i : ℕ) (hi : i < t.length) :
    (edit t j)[i]?.getD false =
      Bool.xor (t[i]?.getD false) (decide (i = j)) := by
  simp only [edit,List.getElem?_mapIdx,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
  by_cases h : i = j <;> simp [h]

lemma read_edit_if (t : List Bool) (j i : ℕ) (hi : i < t.length) :
    (edit t j)[i]?.getD false =
      if i = j then !(t[i]?.getD false) else t[i]?.getD false := by
  rw [read_edit t j i hi]
  by_cases h : i = j <;> simp [h]

lemma small_mono {n low high : ℕ} {t : List Bool} (h : small n low t) (hle : low ≤ high) :
    small n high t := by
  obtain ⟨c,hv,hsize,correct⟩ := h
  exact ⟨c,hv,hsize.trans hle,correct⟩

/-- A single truth-table bit flip costs at most n source gates. -/
theorem small_edit {n bound : ℕ} (hn : 0 < n) (t : List Bool)
    (hlen : t.length = 2^n) (ht : small n bound t) (j : ℕ) (hj : j < 2^n) :
    small n (bound+n) (edit t j) := by
  obtain ⟨c,hc,hsize,correct⟩ := ht
  obtain ⟨d,hd,hdsize,dspec⟩ := flip_point hn c hc (address n j) (length_address n j)
  refine ⟨d,hd,by omega,?_⟩
  intro x hx
  have hi : index x < t.length := by simpa [hx,hlen] using index_lt x
  have heq : (x = address n j) ↔ index x = j := by
    constructor
    · rintro rfl
      exact index_address n j hj
    · intro he
      apply index_injective (hx.trans (length_address n j).symm)
      rwa [index_address n j hj]
  change run d x = (edit t j)[index x]?.getD false
  rw [dspec x hx,correct x hx,read_edit t j (index x) hi]
  change Bool.xor ((t[index x]?).getD false) (decide (x = address n j)) = _
  simp only [heq]

def edits : List ℕ → List Bool → List Bool
  | [], t => t
  | j :: js, t => edits js (edit t j)

lemma length_edits (js : List ℕ) (t : List Bool) : (edits js t).length = t.length := by
  induction js generalizing t with
  | nil => rfl
  | cons j js ih => simp [edits,ih,length_edit]

/-- A list of k truth-table flips costs at most n*k source gates. -/
theorem small_edits {n bound : ℕ} (hn : 0 < n) (js : List ℕ)
    (t : List Bool) (hlen : t.length = 2^n) (ht : small n bound t)
    (hj : ∀ j ∈ js, j < 2^n) :
    small n (bound+n*js.length) (edits js t) := by
  induction js generalizing bound t with
  | nil => simpa [edits] using ht
  | cons j js ih =>
      have hfirst := small_edit hn t hlen ht j (hj j (by simp))
      have hrest := ih (edit t j) (by simpa [length_edit] using hlen) hfirst
        (fun k hk => hj k (List.mem_cons_of_mem _ hk))
      have he : bound+n*(j::js).length = (bound+n)+n*js.length := by simp; ring
      simpa only [edits,he] using hrest

/-- A NO instance cannot be reached from a YES instance with too few point edits. -/
theorem gap_edit_separation {n low high : ℕ} (hn : 0 < n) (js : List ℕ)
    (t : List Bool) (hlen : t.length = 2^n) (yes : small n low t)
    (hj : ∀ j ∈ js, j < 2^n) (no : ¬ small n high (edits js t)) :
    high < low+n*js.length := by
  by_contra h
  exact no (small_mono (small_edits hn js t hlen yes hj) (by omega))


lemma read_edits_once (js : List ℕ) (hd : js.Nodup) (t : List Bool) (i : ℕ) (hi : i < t.length) :
    (edits js t)[i]?.getD false =
      if i ∈ js then !(t[i]?.getD false) else t[i]?.getD false := by
  induction js generalizing t with
  | nil => simp [edits]
  | cons j js ih =>
      obtain ⟨hnot,hd⟩ := List.nodup_cons.mp hd
      rw [edits,ih hd _ (by simpa [length_edit] using hi),read_edit_if t j i hi]
      by_cases he : i = j
      · subst i
        simp [hnot]
      · by_cases hm : i ∈ js <;> simp [he,hm]

def differences (a b : List Bool) : List ℕ :=
  (List.range a.length).filter (fun i => a[i]?.getD false != b[i]?.getD false)

lemma differences_nodup (a b : List Bool) : (differences a b).Nodup :=
  List.Nodup.filter _ List.nodup_range

lemma mem_differences {a b : List Bool} {i : ℕ} :
    i ∈ differences a b ↔ i < a.length ∧ a[i]?.getD false ≠ b[i]?.getD false := by
  simp [differences,List.mem_filter]

lemma edits_differences (a b : List Bool) (hlen : a.length = b.length) :
    edits (differences a b) a = b := by
  apply List.ext_getElem (by simpa [length_edits] using hlen)
  intro i hia hib
  have hi : i < a.length := by simpa [length_edits] using hia
  have hread := read_edits_once (differences a b) (differences_nodup a b) a i hi
  have hval : (edits (differences a b) a)[i]?.getD false = b[i]?.getD false := by
    rw [hread]
    by_cases he : a[i]?.getD false = b[i]?.getD false
    · have hnot : i ∉ differences a b := fun h => (mem_differences.mp h).2 he
      rw [if_neg hnot]
      exact he
    · rw [if_pos (mem_differences.mpr ⟨hi,he⟩)]
      cases ha : a[i]?.getD false <;> cases hb : b[i]?.getD false <;> simp_all
  simpa only [List.getElem?_eq_getElem hia,List.getElem?_eq_getElem hib,Option.getD_some] using hval

/-- Hamming distance for equal-length truth tables. -/
def tableDistance (a b : List Bool) : ℕ := (differences a b).length

/-- Circuit size grows by at most n times the truth-table Hamming distance. -/
theorem small_hamming {n bound : ℕ} (hn : 0 < n) (a b : List Bool)
    (ha : a.length = 2^n) (hb : b.length = 2^n) (hsmall : small n bound a) :
    small n (bound+n*tableDistance a b) b := by
  have h := small_edits hn (differences a b) a ha hsmall
    (fun i hi => by have := (mem_differences.mp hi).1; omega)
  simpa only [edits_differences a b (ha.trans hb.symm),tableDistance] using h

/-- Exact finite separation of the two sides of the R3 circuit-size promise. -/
theorem gap_hamming_separation {n low high : ℕ} (hn : 0 < n) (a b : List Bool)
    (ha : a.length = 2^n) (hb : b.length = 2^n)
    (yes : small n low a) (no : ¬ small n high b) :
    high < low+n*tableDistance a b := by
  by_contra h
  exact no (small_mono (small_hamming hn a b ha hb yes) (by omega))

/-- At q=2,m=10, the YES and NO truth tables differ in at least 51 entries. -/
theorem concrete_gap_distance (a b : List Bool)
    (ha : a.length = 2^20) (hb : b.length = 2^20)
    (yes : small 20 5 a) (no : ¬ small 20 1024 b) :
    51 ≤ tableDistance a b := by
  have h := gap_hamming_separation (by decide : 0 < 20) a b ha hb yes no
  omega


/-- Every edit path from the small side to the large side crosses a point whose
complexity is within n gates of the threshold. This supplies the finite
last-small-before-crossing step without assuming monotonicity along the path. -/
theorem edit_path_boundary {n threshold : ℕ} (hn : 0 < n) (js : List ℕ)
    (t : List Bool) (hlen : t.length = 2^n) (yes : small n threshold t)
    (hj : ∀ j ∈ js, j < 2^n) (no : ¬ small n threshold (edits js t)) :
    ∃ u : List Bool, ∃ j : ℕ, u.length = 2^n ∧ j < 2^n ∧
      small n threshold u ∧ ¬ small n threshold (edit u j) ∧
      ∀ k : ℕ, small n k u → threshold < k+n := by
  classical
  induction js generalizing t with
  | nil => exact (no yes).elim
  | cons j js ih =>
      have hfirst := hj j (by simp)
      by_cases hnext : small n threshold (edit t j)
      · exact ih (edit t j) (by simpa [length_edit] using hlen) hnext
          (fun k hk => hj k (List.mem_cons_of_mem _ hk)) no
      · refine ⟨t,j,hlen,hfirst,yes,hnext,?_⟩
        intro k hk
        by_contra h
        exact hnext (small_mono (small_edit hn t hlen hk j hfirst) (by omega))

lemma index_replicate_false (n : ℕ) : index (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,index_cons,ih]

lemma not_small_zero_of_first_true {n : ℕ} (t : List Bool) (ht : t[0]? = some true) :
    ¬ small n 0 t := by
  rintro ⟨⟨gs,p⟩,_,hsize,correct⟩
  change gs.length ≤ 0 at hsize
  have hnil : gs = [] := List.length_eq_zero_iff.mp (by omega)
  have h := correct (List.replicate n false) (by simp)
  change (wires gs (List.replicate n false))[p]?.getD false =
    t[index (List.replicate n false)]?.getD false at h
  rw [hnil,index_replicate_false,ht] at h
  have hz : (List.replicate n false)[p]?.getD false = false := by
    by_cases hp : p < n <;> simp [hp]
  change (List.replicate n false)[p]?.getD false = true at h
  rw [hz] at h
  cases h

/-- A basis warning: in the registered all-16-binary-functions basis, NOT a and
(NOT a) OR b both have minimum size one. An exact +1 OR-guard lemma from an
AND/OR/NOT basis therefore needs separate cost accounting when translated. -/
theorem guard_basis_counterexample :
    (small 1 1 [true,false] ∧ ¬ small 1 0 [true,false]) ∧
    (small 2 1 [true,true,false,true] ∧ ¬ small 2 0 [true,true,false,true]) := by
  constructor
  · refine ⟨?_,not_small_zero_of_first_true _ rfl⟩
    refine ⟨([(fun (a _ : Bool) => !a,0,0)],1),?_,by decide,?_⟩
    · constructor
      · decide
      · intro i hi
        have : i = 0 := by simpa using hi
        subst i
        norm_num
    · intro x hx
      cases x with
      | nil => simp at hx
      | cons a xs =>
          have : xs = [] := List.length_eq_zero_iff.mp (by simpa using hx)
          subst xs
          cases a <;> decide +kernel
  · refine ⟨?_,not_small_zero_of_first_true _ rfl⟩
    refine ⟨([(fun (a b : Bool) => !a || b,0,1)],2),?_,by decide,?_⟩
    · constructor
      · decide
      · intro i hi
        have : i = 0 := by simpa using hi
        subst i
        norm_num
    · intro x hx
      cases x with
      | nil => simp at hx
      | cons a xs =>
          cases xs with
          | nil => simp at hx
          | cons b ys =>
              have : ys = [] := List.length_eq_zero_iff.mp (by simpa using hx)
              subst ys
              cases a <;> cases b <;> decide +kernel

/-! Exact Hamming-ball volumes and robust finite circuit counting. -/

def differenceMask {N : ℕ} (a b : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i => a i ≠ b i)

def flipMask {N : ℕ} (a : Fin N → Bool) (s : Finset (Fin N)) : Fin N → Bool :=
  fun i => if i ∈ s then !(a i) else a i

lemma differenceMask_flipMask {N : ℕ} (a : Fin N → Bool) (s : Finset (Fin N)) :
    differenceMask a (flipMask a s) = s := by
  ext i
  cases a i <;> simp [differenceMask, flipMask]

lemma flipMask_differenceMask {N : ℕ} (a b : Fin N → Bool) :
    flipMask a (differenceMask a b) = b := by
  funext i
  cases h : a i <;> cases k : b i <;> simp [differenceMask, flipMask, h, k]

lemma flipMask_injective {N : ℕ} (a : Fin N → Bool) : Function.Injective (flipMask a) := by
  intro s t h
  simpa only [differenceMask_flipMask] using congrArg (differenceMask a) h

def errorMasks (N r : ℕ) : Finset (Finset (Fin N)) :=
  Finset.univ.powerset.filter (fun s => s.card ≤ r)

lemma mem_errorMasks {N r : ℕ} (s : Finset (Fin N)) :
    s ∈ errorMasks N r ↔ s.card ≤ r := by simp [errorMasks]

def ballVolume (N r : ℕ) : ℕ := ∑ k ∈ Finset.range (r+1), N.choose k

lemma errorMasks_card (N r : ℕ) : (errorMasks N r).card = ballVolume N r := by
  have split := Finset.card_eq_sum_card_fiberwise (s := errorMasks N r)
    (t := Finset.range (r+1)) (f := Finset.card)
    (by intro s hs; exact Finset.mem_range.mpr (by simpa using (mem_errorMasks s).mp hs))
  rw [split]
  unfold ballVolume
  apply Finset.sum_congr rfl
  intro k hk
  have heq : (errorMasks N r).filter (fun s => s.card = k) =
      (Finset.univ : Finset (Fin N)).powersetCard k := by
    ext s
    simp only [Finset.mem_filter, mem_errorMasks, Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, he⟩; exact ⟨Finset.subset_univ _, he⟩
    · rintro ⟨_, he⟩; exact ⟨by have := Finset.mem_range.mp hk; omega, he⟩
  simp only [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

def hammingBall {N : ℕ} (a : Fin N → Bool) (r : ℕ) : Finset (Fin N → Bool) :=
  (errorMasks N r).image (flipMask a)

lemma mem_hammingBall {N r : ℕ} (a b : Fin N → Bool) :
    b ∈ hammingBall a r ↔ hammingDist a b ≤ r := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
    change (differenceMask a (flipMask a s)).card ≤ r
    rw [differenceMask_flipMask]
    exact (mem_errorMasks s).mp hs
  · intro h
    apply Finset.mem_image.mpr
    exact ⟨differenceMask a b, (mem_errorMasks _).mpr h, flipMask_differenceMask a b⟩

theorem hammingBall_card {N : ℕ} (a : Fin N → Bool) (r : ℕ) :
    (hammingBall a r).card = ballVolume N r := by
  rw [hammingBall, Finset.card_image_of_injective _ (flipMask_injective a), errorMasks_card]

theorem ballVolume_le {N r : ℕ} (hN : 1 ≤ N) :
    ballVolume N r ≤ (r+1) * N^r := by
  calc
    ballVolume N r ≤ ∑ _k ∈ Finset.range (r+1), N^r := by
      apply Finset.sum_le_sum
      intro k hk
      exact (Nat.choose_le_pow N k).trans (Nat.pow_le_pow_right hN (by
        have := Finset.mem_range.mp hk; omega))
    _ = (r+1) * N^r := by simp

def nearby {N : ℕ} (S : Finset (Fin N → Bool)) (r : ℕ) : Finset (Fin N → Bool) :=
  S.biUnion (fun a => hammingBall a r)

lemma mem_nearby {N r : ℕ} (S : Finset (Fin N → Bool)) (b : Fin N → Bool) :
    b ∈ nearby S r ↔ ∃ a ∈ S, hammingDist a b ≤ r := by
  simp [nearby, mem_hammingBall]

theorem nearby_card_le {N : ℕ} (S : Finset (Fin N → Bool)) (r : ℕ) :
    (nearby S r).card ≤ S.card * ballVolume N r := by
  calc
    (nearby S r).card ≤ ∑ a ∈ S, (hammingBall a r).card := Finset.card_biUnion_le
    _ = S.card * ballVolume N r := by simp [hammingBall_card]

theorem exists_far_table {N r : ℕ} (S : Finset (Fin N → Bool))
    (budget : S.card * ballVolume N r < 2^N) :
    ∃ b : Fin N → Bool, ∀ a ∈ S, r < hammingDist a b := by
  classical
  by_contra! h
  have sub : Finset.univ ⊆ nearby S r := by
    intro b _
    exact (mem_nearby S b).mpr (h b)
  have total : 2^N ≤ (nearby S r).card := by
    simpa using Finset.card_le_card sub
  exact (Nat.not_le_of_lt budget) (total.trans (nearby_card_le S r))

theorem far_tables_card_lower_bound {N r : ℕ} (hN : 0 < N)
    (S : Finset (Fin N → Bool)) (budget : S.card * ballVolume N r ≤ 2^(N-1)) :
    2^(N-1) ≤ (Finset.univ.filter (fun b => ∀ a ∈ S, r < hammingDist a b)).card := by
  classical
  have far_eq : Finset.univ.filter (fun b => ∀ a ∈ S, r < hammingDist a b) =
      Finset.univ \ nearby S r := by
    ext b
    simp [mem_nearby]
  rw [far_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have bound := (nearby_card_le S r).trans budget
  have total : 2^N = 2 * 2^(N-1) := by
    calc
      2^N = 2^((N-1)+1) := by congr 1; omega
      _ = 2 * 2^(N-1) := by rw [pow_succ]; ring
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  omega


noncomputable def robustHardTables (n bound r : ℕ) : Finset (Fin (2^n) → Bool) := by
  classical
  exact Finset.univ.filter (fun b => ∀ a ∈ smallTables n bound, r < hammingDist a b)

lemma mem_smallTables {n bound : ℕ} (a : Fin (2^n) → Bool) :
    a ∈ smallTables n bound ↔ small n bound (List.ofFn a) := by
  classical
  simp [smallTables]

lemma mem_robustHardTables {n bound r : ℕ} (b : Fin (2^n) → Bool) :
    b ∈ robustHardTables n bound r ↔ ∀ a ∈ smallTables n bound, r < hammingDist a b := by
  classical
  simp [robustHardTables]

/-- If the code count times the Hamming-ball volume covers at most half the space,
at least half of all truth tables are farther than r from every small circuit. -/
theorem robustHardTables_card_lower_bound {n bound r : ℕ} (hn : 0 < n)
    (budget : ((bound+1) * (16*(n+bound)^2)^bound * (n+bound)) *
      ballVolume (2^n) r ≤ 2^(2^n-1)) :
    2^(2^n-1) ≤ (robustHardTables n bound r).card := by
  apply far_tables_card_lower_bound (pow_pos (by decide : 0 < (2 : ℕ)) n)
    (smallTables n bound)
  exact (Nat.mul_le_mul_right _ (smallTables_card_le hn)).trans budget

/-- For 20-input functions, at least half of all truth tables require more than
50,000 bit changes to agree with any circuit of at most 1,024 gates. This is a
finite counting statement and supplies no explicit hard function. -/
theorem concrete_robust_hard_tables :
    2^(2^20-1) ≤ (robustHardTables 20 1024 50000).card := by
  have hc : (smallTables 20 1024).card ≤ 2^26650 := by
    have h := (smallTables_card_le (bound := 1024) (by decide : 0 < 20)).trans
      (code_count_le_pow (by decide : 0 < 20))
    have he : (1024+1)*(6+2*Nat.log 2 (20+1024)) = 26650 := by decide +kernel
    rwa [he] at h
  have hv : ballVolume (2^20) 50000 ≤ 2^1000016 := by
    calc
      ballVolume (2^20) 50000 ≤ (50000+1)*(2^20)^50000 :=
        ballVolume_le (by norm_num)
      _ ≤ 2^16*(2^20)^50000 := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^1000016 := by rw [← pow_mul, ← pow_add]
  apply far_tables_card_lower_bound (by norm_num : 0 < (2 : ℕ)^20)
    (smallTables 20 1024)
  calc
    (smallTables 20 1024).card * ballVolume (2^20) 50000 ≤
        2^26650 * 2^1000016 := Nat.mul_le_mul hc hv
    _ = 2^1026666 := by rw [← pow_add]
    _ ≤ 2^(2^20-1) := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
      (by decide +kernel : 1026666 ≤ 2^20-1)

theorem concrete_robust_hard_nonempty : (robustHardTables 20 1024 50000).Nonempty :=
  Finset.card_pos.mp ((pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le
    concrete_robust_hard_tables)

end PNPCircuitSupport
