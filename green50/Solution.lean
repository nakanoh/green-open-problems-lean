module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Density
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Green 50 for downsets in the binary cube

The main theorem is `Green50.green_50.variants.downset`.
The stronger `downset_three` uses three summands, zero translate, and constant 3/2.
This is the downset case only. For Green's problem statement, see
https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=25

Reference: B. Green and T. Tao, Freiman's theorem in finite fields via extremal
set theory, arXiv:math/0703668v1, Lemma 2.11, Proposition 3.2, and the remarks
at the end of Section 4. We prove a slightly weaker constant by direct coordinate
induction with integer inequalities. No compression theorem is assumed.
See also P. Frankl, The shifting technique in extremal set theory (1987),
Corollary 8.4, equation (8.8), on cross-wise intersecting families.
-/

@[expose] public section

set_option autoImplicit false
open scoped Pointwise

namespace Green50

/-- Hereditary with respect to containment of the sets of nonzero coordinates. -/
def IsDownset {n : ℕ} (A : Finset (Fin n → ZMod 2)) : Prop :=
  ∀ x ∈ A, ∀ y : Fin n → ZMod 2, (∀ i, y i ≠ 0 → x i ≠ 0) → y ∈ A

namespace DownsetProof

abbrev Vec (n : ℕ) := Fin n → ZMod 2

def holes {n : ℕ} (x y z : Vec n) : ℕ :=
  ∑ i : Fin n, if x i = 0 ∧ y i = 0 ∧ z i = 0 then 1 else 0

def slice {n : ℕ} (A : Finset (Vec (n + 1))) (b : ZMod 2) : Finset (Vec n) :=
  Finset.univ.filter fun x => (@Fin.cons n (fun _ => ZMod 2) b x) ∈ A

theorem mem_slice {n : ℕ} {A : Finset (Vec (n + 1))} {b : ZMod 2} {x : Vec n} :
    x ∈ slice A b ↔ (@Fin.cons n (fun _ => ZMod 2) b x) ∈ A := by
  simp [slice]

theorem slice_down {n : ℕ} {A : Finset (Vec (n + 1))} (h : IsDownset A)
    (b : ZMod 2) : IsDownset (slice A b) := by
  intro x hx y hy
  apply mem_slice.mpr
  apply h _ (mem_slice.mp hx)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa only [Fin.cons_succ] using hy j

theorem slice_card {n : ℕ} {A : Finset (Vec (n + 1))} (h : IsDownset A) :
    (slice A 1).card ≤ (slice A 0).card := by
  apply Finset.card_le_card
  intro x hx
  apply mem_slice.mpr
  apply h _ (mem_slice.mp hx)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem card_slice {n : ℕ} (A : Finset (Vec (n + 1))) (b : ZMod 2) :
    (slice A b).card = (A.filter (fun x => x 0 = b)).card := by
  refine Finset.card_bij (fun x _ => @Fin.cons n (fun _ => ZMod 2) b x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨mem_slice.mp hx, Fin.cons_zero ..⟩
  · intro x _ y _ e
    exact (Fin.cons_inj.mp e).2
  · intro y hy
    obtain ⟨hyA, rfl⟩ := Finset.mem_filter.mp hy
    have hyt : (@Fin.cons n (fun _ => ZMod 2) (y 0) (Fin.tail y)) = y :=
      Fin.cons_self_tail y
    exact ⟨Fin.tail y, mem_slice.mpr (hyt.symm ▸ hyA), hyt⟩

theorem card_split {n : ℕ} (A : Finset (Vec (n + 1))) :
    A.card = (slice A 0).card + (slice A 1).card := by
  have e : ∀ b : ZMod 2, (b = 1) ↔ (¬ b = 0) := by decide
  rw [card_slice, card_slice]
  simp_rw [e]
  exact (Finset.card_filter_add_card_filter_not (s := A) (fun x => x 0 = 0)).symm

/-- The scalar inequality for the two possible orders of the central term and the
inductive bound. All the variables, including the powers below, are natural numbers. -/
private theorem triple_cube (M R : ℕ) (h4 : M ≤ 4 * R) :
    (M + min M R) ^ 3 ≤ M ^ 2 * (8 * R) := by
  rcases le_total M R with h | h
  · rw [min_eq_left h]
    calc
      (M + M) ^ 3 = M ^ 2 * (8 * M) := by ring
      _ ≤ M ^ 2 * (8 * R) := by gcongr
  · rw [min_eq_right h]
    have ha : M * M + 4 * R * R ≤ 5 * M * R := by
      zify at h h4 ⊢
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h4)]
    have hb := Nat.mul_le_mul_left M ha
    have hc := Nat.mul_le_mul_right (R ^ 2) h
    nlinarith only [hb, hc]

/-- Combine the four estimates from the fibers with prefixes 000, 100, 010 and 001.
Multiplication by the square of the 000 term avoids any division by fiber sizes. -/
private theorem triple_combine {p R a b c x y z : ℕ} (hp : 0 < p)
    (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c)
    (h0 : p * a * b * c ≤ 4 * R)
    (h1 : p * x * b * c ≤ R) (h2 : p * a * y * c ≤ R) (h3 : p * a * b * z ≤ R) :
    p * (a + x) * (b + y) * (c + z) ≤ 8 * R := by
  by_cases ha : a = 0
  · have h : x = 0 := by omega
    simp [ha, h]
  by_cases hb : b = 0
  · have h : y = 0 := by omega
    simp [hb, h]
  by_cases hc : c = 0
  · have h : z = 0 := by omega
    simp [hc, h]
  let M := p * a * b * c
  have hM : 0 < M := by unfold M; positivity
  have hx' : p * x * b * c ≤ min M R := le_min (by unfold M; gcongr) h1
  have hy' : p * a * y * c ≤ min M R := le_min (by unfold M; gcongr) h2
  have hz' : p * a * b * z ≤ min M R := le_min (by unfold M; gcongr) h3
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hM 2)
  calc
    M ^ 2 * (p * (a + x) * (b + y) * (c + z)) =
        (M + p * x * b * c) * (M + p * a * y * c) * (M + p * a * b * z) := by
          unfold M
          ring
    _ ≤ (M + min M R) * (M + min M R) * (M + min M R) := by gcongr
    _ = (M + min M R) ^ 3 := by ring
    _ ≤ M ^ 2 * (8 * R) := triple_cube M R h0

private theorem triple_card_zero {n : ℕ} (A B C : Finset (Vec n)) :
    4 ^ (0 : ℕ) * A.card * B.card * C.card ≤ 8 ^ n := by
  have hcard (S : Finset (Vec n)) : S.card ≤ 2 ^ n := by
    simpa [Vec, Fintype.card_fun, ZMod.card] using Finset.card_le_univ S
  calc
    _ ≤ 4 ^ (0 : ℕ) * 2 ^ n * 2 ^ n * 2 ^ n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hcard A)) (hcard B)) (hcard C)
    _ = (2 * 2 * 2) ^ n := by rw [pow_zero, one_mul, mul_pow, mul_pow]
    _ = 8 ^ n := rfl

private theorem holes_cons {n : ℕ} (i j k : ZMod 2) (x y z : Vec n) :
    holes (@Fin.cons n (fun _ => ZMod 2) i x)
      (@Fin.cons n (fun _ => ZMod 2) j y) (@Fin.cons n (fun _ => ZMod 2) k z) =
      (if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0) + holes x y z := by
  simp only [holes, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- A bound on the product of three down-set sizes when every triple misses at least
`t` coordinates. The three families may be distinct and may be empty. -/
theorem triple_bound {n : ℕ} (A B C : Finset (Vec n)) (ha : IsDownset A)
    (hb : IsDownset B) (hc : IsDownset C) (t : ℕ)
    (ht : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, t ≤ holes x y z) :
    4 ^ t * A.card * B.card * C.card ≤ 8 ^ n := by
  revert A B C ha hb hc t ht
  induction n with
  | zero =>
    intro A B C ha hb hc t ht
    by_cases hA : A.Nonempty
    · obtain ⟨x, hx⟩ := hA
      by_cases hB : B.Nonempty
      · obtain ⟨y, hy⟩ := hB
        by_cases hC : C.Nonempty
        · obtain ⟨z, hz⟩ := hC
          have ht0 : t = 0 := by simpa [holes] using ht x hx y hy z hz
          subst t
          exact triple_card_zero A B C
        · simp [Finset.not_nonempty_iff_eq_empty.mp hC]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hB]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA]
  | succ n ih =>
    intro A B C ha hb hc t ht
    cases t with
    | zero => exact triple_card_zero A B C
    | succ t =>
      have hs (i j k : ZMod 2) :
          ∀ x ∈ slice A i, ∀ y ∈ slice B j, ∀ z ∈ slice C k,
            t + 1 ≤ (if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0) + holes x y z := by
        intro x hx y hy z hz
        rw [← holes_cons i j k x y z]
        exact ht _ (mem_slice.mp hx) _ (mem_slice.mp hy) _ (mem_slice.mp hz)
      have h000 := ih _ _ _ (slice_down ha 0) (slice_down hb 0) (slice_down hc 0) t
        (by
          intro x hx y hy z hz
          have h := hs 0 0 0 x hx y hy z hz
          simp at h
          omega)
      have h100 := ih _ _ _ (slice_down ha 1) (slice_down hb 0) (slice_down hc 0) (t + 1)
        (by simpa using hs 1 0 0)
      have h010 := ih _ _ _ (slice_down ha 0) (slice_down hb 1) (slice_down hc 0) (t + 1)
        (by simpa using hs 0 1 0)
      have h001 := ih _ _ _ (slice_down ha 0) (slice_down hb 0) (slice_down hc 1) (t + 1)
        (by simpa using hs 0 0 1)
      rw [card_split A, card_split B, card_split C, pow_succ 8, Nat.mul_comm (8 ^ n) 8]
      refine triple_combine (p := 4 ^ (t + 1)) (R := 8 ^ n) (by positivity)
        (slice_card ha) (slice_card hb) (slice_card hc) ?_ h100 h010 h001
      calc
        _ = 4 * (4 ^ t * (slice A 0).card * (slice B 0).card * (slice C 0).card) := by
          rw [pow_succ]
          ring
        _ ≤ 4 * 8 ^ n := Nat.mul_le_mul_left 4 h000

/-- Choose a triple with the smallest number of simultaneously zero positions. -/
theorem good_triple {n : ℕ} {A : Finset (Vec n)} (hA : A.Nonempty) (h : IsDownset A) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 4 ^ holes x y z * A.card ^ 3 ≤ 8 ^ n := by
  obtain ⟨⟨x, y, z⟩, he, hmin⟩ := Finset.exists_min_image (A ×ˢ (A ×ˢ A))
    (fun w => holes w.1 w.2.1 w.2.2) (hA.product (hA.product hA))
  simp only [Finset.mem_product] at he
  refine ⟨x, he.1, y, he.2.1, z, he.2.2, ?_⟩
  calc
    _ = 4 ^ holes x y z * A.card * A.card * A.card := by ring
    _ ≤ 8 ^ n := triple_bound A A A h h h (holes x y z) (by
      intro p hp q hq r hr
      exact hmin (p, q, r) (by simp [hp, hq, hr]))

def covered {n : ℕ} (x y z : Vec n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ¬(x i = 0 ∧ y i = 0 ∧ z i = 0)

theorem holes_add_covered {n : ℕ} (x y z : Vec n) :
    holes x y z + (covered x y z).card = n := by
  unfold holes covered
  rw [← Finset.card_filter, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fin]

/-- Extend a function on the chosen coordinates by zero elsewhere. -/
def extend0 {n : ℕ} (s : Finset (Fin n)) :
    (↥s → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun f i := if h : i ∈ s then f ⟨i, h⟩ else 0
  map_add' f g := by
    funext i
    by_cases h : i ∈ s <;> simp [h]
  map_smul' r f := by
    funext i
    by_cases h : i ∈ s <;> simp [h]

theorem extend0_finrank {n : ℕ} (s : Finset (Fin n)) :
    Module.finrank (ZMod 2) (extend0 s).range = s.card := by
  have hinj : Function.Injective (extend0 s) := by
    intro f g h
    funext i
    simpa [extend0, i.property] using congrFun h i.val
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_coe]

/-- Give each nonzero coordinate to the first of the three supports containing it. -/
theorem mem_three {n : ℕ} {A : Finset (Vec n)} (h : IsDownset A)
    {x y z w : Vec n} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hw : ∀ i, x i = 0 → y i = 0 → z i = 0 → w i = 0) :
    w ∈ (3 : ℕ) • A := by
  let u : Vec n := fun i => if x i = 0 then 0 else w i
  let v : Vec n := fun i => if x i = 0 ∧ y i ≠ 0 then w i else 0
  let r : Vec n := fun i => if x i = 0 ∧ y i = 0 then w i else 0
  have hu : u ∈ A := h x hx u (by
    intro i hn he
    exact hn (by simp [u, he]))
  have hv : v ∈ A := h y hy v (by
    intro i hn he
    exact hn (by simp [v, he]))
  have hr : r ∈ A := h z hz r (by
    intro i hn he
    apply hn
    by_cases hi : x i = 0
    · by_cases hj : y i = 0
      · simp [r, hi, hj, hw i hi hj he]
      · simp [r, hj]
    · simp [r, hi])
  have he : u + v + r = w := by
    funext i
    by_cases hi : x i = 0 <;> by_cases hj : y i = 0 <;> simp [u, v, r, hi, hj]
  have h3 : (3 : ℕ) • A = A + A + A := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, two_nsmul]
  rw [h3, ← he]
  exact Finset.add_mem_add (Finset.add_mem_add hu hv) hr

theorem range_subset_three {n : ℕ} {A : Finset (Vec n)} (h : IsDownset A)
    {x y z : Vec n} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    ((extend0 (covered x y z)).range : Set (Vec n)) ⊆ ↑((3 : ℕ) • A) := by
  rintro _ ⟨f, rfl⟩
  apply mem_three h hx hy hz
  intro i hi hj hk
  change (if h' : i ∈ covered x y z then f ⟨i, h'⟩ else 0) = 0
  exact dite_eq_right (by simp [covered, hi, hj, hk])

/-- Convert the integer estimate into the real-valued lower bound without rounding. -/
theorem dimension_bound {n t d : ℕ} {A : Finset (Vec n)} (hA : A.Nonempty)
    (h : 4 ^ t * A.card ^ 3 ≤ 8 ^ n) (hc : t + d = n) :
    (n : ℝ) - (3 / 2 : ℝ) * Real.logb 2 (1 / (A.dens : ℝ)) ≤ (d : ℝ) := by
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hd : (A.dens : ℝ) = (A.card : ℝ) / 2 ^ n := by
    simp only [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast,
      Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_cast
  have hr : (4 : ℝ) ^ t * (A.card : ℝ) ^ 3 ≤ (8 : ℝ) ^ n := by exact_mod_cast h
  have H := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hr
  have h2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, h2]
    norm_num
  have h8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, h2]
    norm_num
  rw [Real.logb_mul (by positivity) (by positivity)] at H
  simp only [Real.logb_pow, h4, h8, Nat.cast_ofNat] at H
  rw [hd, one_div, inv_div, Real.logb_div (by positivity) hp.ne', Real.logb_pow, h2]
  have hc' : (t : ℝ) + d = n := by exact_mod_cast hc
  linarith only [H, hc']

end DownsetProof

open DownsetProof

/-- For a nonempty downset, three summands already contain a subspace with
codimension at most (3/2) log₂(1/α). -/
theorem green_50.variants.downset_three :
    ∀ n : ℕ, ∀ A : Finset (Fin n → ZMod 2),
    A.Nonempty → IsDownset A →
    let α : ℝ := A.dens
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      (W : Set (Fin n → ZMod 2)) ⊆ ↑(3 • A) ∧
      (n : ℝ) - (3 / 2 : ℝ) * Real.logb 2 (1 / α) ≤ Module.finrank (ZMod 2) W := by
  intro n A hA h
  obtain ⟨x, hx, y, hy, z, hz, hb⟩ := good_triple hA h
  refine ⟨(extend0 (covered x y z)).range, range_subset_three h hx hy hz, ?_⟩
  rw [extend0_finrank]
  exact dimension_bound hA hb (holes_add_covered x y z)

/-- Green's Problem 50 restricted to nonempty downsets, in the quantifier order
of the original conjecture. The witnesses are C = 3/2 and v = 0. -/
theorem green_50.variants.downset :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ∀ A : Finset (Fin n → ZMod 2),
    A.Nonempty → IsDownset A →
    let α : ℝ := A.dens
    ∃ (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2),
      v +ᵥ (W : Set (Fin n → ZMod 2)) ⊆ ↑(10 • A) ∧
      (n : ℝ) - C * Real.logb 2 (1 / α) ≤ Module.finrank (ZMod 2) W := by
  refine ⟨3 / 2, by norm_num, ?_⟩
  intro n A hA h
  obtain ⟨W, hw, hdim⟩ := green_50.variants.downset_three n A hA h
  obtain ⟨x, hx⟩ := hA
  have h0 : (0 : Fin n → ZMod 2) ∈ A := h x hx 0 (by simp)
  have hp : (3 : ℕ) • A ⊆ (10 : ℕ) • A := by
    rw [show (10 : ℕ) = 3 + 7 from rfl, add_nsmul]
    exact Finset.subset_add_left _ (Finset.zero_mem_nsmul h0)
  refine ⟨W, 0, ?_, hdim⟩
  intro a ha
  obtain ⟨u, hu, e⟩ := Set.mem_vadd_set.mp ha
  change 0 + u = a at e
  rw [zero_add] at e
  subst a
  exact hp (hw hu)

end Green50
