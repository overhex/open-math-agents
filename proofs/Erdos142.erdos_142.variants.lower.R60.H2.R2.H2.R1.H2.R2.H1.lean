import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering an interval by translates

For each point still uncovered, the elements of the dense set determine distinct shifts
in the range from zero to twice the interval length minus one. Averaging over the shifts
shows that one shift covers at least a fraction `1 / (2q)` of the remaining points.
Iterating gives the stated logarithmic bound, including for intervals of length one.
-/

open scoped Classical
open Finset

private theorem cover_average {N : ℕ} (hN : 0 < N) (A U : Finset ℕ)
    (hA : A ⊆ Icc 1 N) (hU : U ⊆ Icc 1 N) :
    ∃ s ∈ range (2 * N), U.card * A.card ≤
      2 * N * (U.filter (fun x => ∃ y ∈ A, y + s = x + N)).card := by
  classical
  let shifts := range (2 * N)
  let hit (x s : ℕ) : Prop := ∃ y ∈ A, y + s = x + N
  let count (s : ℕ) := (U.filter (fun x => hit x s)).card
  have hrow (x : ℕ) (hx : x ∈ U) : A.card ≤ (shifts.filter (hit x)).card := by
    obtain ⟨hx0, hxN⟩ := mem_Icc.mp (hU hx)
    apply card_le_card_of_injOn (fun y : ℕ => x + N - y)
    · intro y hy
      obtain ⟨hy0, hyN⟩ := mem_Icc.mp (hA hy)
      refine mem_filter.mpr ⟨mem_range.mpr ?_, y, hy, ?_⟩
      · change x + N - y < 2 * N
        omega
      · change y + (x + N - y) = x + N
        omega
    · intro y hy z hz heq
      have hyN := (mem_Icc.mp (hA hy)).2
      have hzN := (mem_Icc.mp (hA hz)).2
      change x + N - y = x + N - z at heq
      omega
  have hswap : (∑ x ∈ U, (shifts.filter (hit x)).card) = ∑ s ∈ shifts, count s := by
    simp only [count, card_eq_sum_ones, sum_filter]
    exact sum_comm
  obtain ⟨s, hs, hmax⟩ := exists_max_image shifts count
    ⟨0, mem_range.mpr (by omega)⟩
  refine ⟨s, hs, ?_⟩
  calc
    U.card * A.card = ∑ _ ∈ U, A.card := by simp
    _ ≤ ∑ x ∈ U, (shifts.filter (hit x)).card := sum_le_sum hrow
    _ = ∑ t ∈ shifts, count t := hswap
    _ ≤ ∑ _ ∈ shifts, count s := sum_le_sum hmax
    _ = 2 * N * count s := by simp [shifts]

private theorem cover_decay (N q : ℕ) (hN : 0 < N) (hq : 0 < q) :
    ∃ m : ℕ, (m : ℝ) ≤ 4 * (q : ℝ) * (1 + Real.log (N : ℝ)) ∧
      (N : ℝ) * (1 - 1 / (2 * (q : ℝ))) ^ m < 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hd : (0 : ℝ) < 2 * q := by positivity
  let t : ℝ := 2 * q * (1 + Real.log (N : ℝ))
  have ht : 1 ≤ t := by
    dsimp [t]
    nlinarith [mul_nonneg (by positivity : 0 ≤ (q : ℝ)) hlog]
  let m : ℕ := ⌈t⌉₊
  have hlow : t ≤ (m : ℝ) := Nat.le_ceil t
  refine ⟨m, ?_, ?_⟩
  · have hu : (m : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ t)
    change (m : ℝ) ≤ 4 * (q : ℝ) * (1 + Real.log (N : ℝ))
    dsimp [t] at ht hu
    linarith
  · have hbase : 0 ≤ (1 : ℝ) - 1 / (2 * q) := by
      apply sub_nonneg.mpr
      apply (div_le_one hd).mpr
      linarith
    have hbound : (1 : ℝ) - 1 / (2 * q) ≤ Real.exp (-(1 / (2 * (q : ℝ)))) := by
      linarith only [Real.add_one_le_exp (-(1 / (2 * (q : ℝ))))]
    have he : Real.log (N : ℝ) < (m : ℝ) / (2 * q) := by
      apply (lt_div_iff₀ hd).mpr
      dsimp [t] at hlow
      nlinarith only [hlow, hd]
    calc
      (N : ℝ) * (1 - 1 / (2 * (q : ℝ))) ^ m ≤
          N * Real.exp (-(1 / (2 * (q : ℝ)))) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hbound m) hn.le
      _ = Real.exp (Real.log (N : ℝ) - (m : ℝ) / (2 * q)) := by
        rw [← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add, Real.exp_log hn]
        congr 2
        ring
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)

private theorem greedy_cover (N q : ℕ) (hN : 0 < N) (hq : 0 < q)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hdensity : N ≤ q * A.card) (m : ℕ) :
    ∃ (s : ℕ → ℕ) (U : Finset ℕ), U ⊆ Icc 1 N ∧
      (U.card : ℝ) ≤ N * (1 - 1 / (2 * (q : ℝ))) ^ m ∧
      ∀ x ∈ Icc 1 N, x ∉ U → ∃ j < m, ∃ y ∈ A, y + s j = x + N := by
  classical
  induction m with
  | zero => exact ⟨fun _ => 0, Icc 1 N, Subset.rfl, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, U, hU, hcard, hcovered⟩ := ih
    obtain ⟨v, _, hv⟩ := cover_average hN A U hA hU
    let E := U.filter (fun x => ∃ y ∈ A, y + v = x + N)
    change U.card * A.card ≤ 2 * N * E.card at hv
    have hcount : U.card ≤ 2 * q * E.card := by
      apply Nat.le_of_mul_le_mul_left _ hN
      calc
        N * U.card ≤ (q * A.card) * U.card := Nat.mul_le_mul_right _ hdensity
        _ = q * (U.card * A.card) := by ring
        _ ≤ q * (2 * N * E.card) := Nat.mul_le_mul_left _ hv
        _ = N * (2 * q * E.card) := by ring
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have denom : (0 : ℝ) < 2 * q := by positivity
    have factor : 0 ≤ (1 : ℝ) - 1 / (2 * q) := by
      apply sub_nonneg.mpr
      apply (div_le_one denom).mpr
      linarith
    have removed : (U.card : ℝ) / (2 * q) ≤ E.card := by
      apply (div_le_iff₀ denom).mpr
      rw [mul_comm]
      exact_mod_cast hcount
    have hEU : E ⊆ U := filter_subset _ _
    refine ⟨Function.update s m v, U \ E, sdiff_subset.trans hU, ?_, ?_⟩
    · calc
        ((U \ E).card : ℝ) = (U.card : ℝ) - E.card := by
          rw [card_sdiff_of_subset hEU, Nat.cast_sub (card_le_card hEU)]
        _ ≤ (U.card : ℝ) * (1 - 1 / (2 * q)) := by
          rw [mul_sub, mul_one, mul_one_div]
          linarith
        _ ≤ (N * (1 - 1 / (2 * (q : ℝ))) ^ m) * (1 - 1 / (2 * q)) :=
          mul_le_mul_of_nonneg_right hcard factor
        _ = _ := by rw [pow_succ, mul_assoc]
    · intro x hx hrem
      by_cases hxU : x ∈ U
      · have hxE : x ∈ E := by
          by_contra hh
          exact hrem (mem_sdiff.mpr ⟨hxU, hh⟩)
        obtain ⟨y, hy, he⟩ := (mem_filter.mp hxE).2
        exact ⟨m, Nat.lt_succ_self _, y, hy, by simpa using he⟩
      · obtain ⟨i, hi, y, hy, he⟩ := hcovered x hx hxU
        exact ⟨i, by omega, y, hy, by simpa [Function.update_of_ne (Nat.ne_of_lt hi)] using he⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R2.H1 := by
  intro N q A hN hA hdensity
  have hq : 0 < q := by
    by_contra! hz
    simp [show q = 0 by omega] at hdensity
    omega
  obtain ⟨m, hm, hdecay⟩ := cover_decay N q hN hq
  obtain ⟨s, U, _, hcard, hcovered⟩ := greedy_cover N q hN hq A hA hdensity m
  have hsmall : (U.card : ℝ) < 1 := lt_of_le_of_lt hcard hdecay
  have hzero : U.card < 1 := by exact_mod_cast hsmall
  have hempty : U = ∅ := card_eq_zero.mp (by omega)
  refine ⟨m, hm, fun j => s j.val, ?_⟩
  intro x hx
  obtain ⟨i, hi, y, hy, he⟩ := hcovered x hx (by simp [hempty])
  exact ⟨⟨i, hi⟩, y, hy, he⟩
