import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# A rank-bias inequality for products of integer intervals

This is the key inequality in the proof of the complete sign rule for
MathOverflow 486510. The partition-pair grouping and strictness argument
are given in the accompanying manuscript.
-/

namespace MO486510

private theorem sum_reflect (c : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ Finset.range (c + 1), f (c - j)) = ∑ j ∈ Finset.range (c + 1), f j := by
  apply Finset.sum_bij (fun j _ => c - j)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj h
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ⟨c - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

/-- Number of tuples with the given total, one coordinate per capacity. -/
def rankCount : List ℕ → ℤ → ℤ
  | [], s => if s = 0 then 1 else 0
  | c :: cs, s => ∑ j ∈ Finset.range (c + 1), rankCount cs (s - (j : ℤ))

private theorem rankCount_reflect (cs : List ℕ) (s : ℤ) :
    rankCount cs ((cs.sum : ℤ) - s) = rankCount cs s := by
  induction cs generalizing s with
  | nil =>
    simp [rankCount]
  | cons c cs ih =>
    simp only [rankCount, List.sum_cons, Nat.cast_add]
    rw [← sum_reflect c (fun j => rankCount cs (s - (j : ℤ)))]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hcast : ((c - j : ℕ) : ℤ) = (c : ℤ) - (j : ℤ) :=
      Int.natCast_sub (by omega)
    rw [hcast, ← ih]
    congr 1
    omega

private theorem compare_left {B : ℤ → ℤ} {C : ℤ}
    (hsym : ∀ s, B (C - s) = B s)
    (hstep : ∀ s, 2 * s < C → B s ≤ B (s + 1))
    {x y : ℤ} (hxy : x ≤ y) (hsum : x + y ≤ C) :
    B x ≤ B y := by
  have hmono (a : ℤ) (d : ℕ) (h : 2 * (a + (d : ℤ)) ≤ C) :
      B a ≤ B (a + (d : ℤ)) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h₁ := ih (by omega)
      have h₂ := hstep (a + (d : ℤ)) (by omega)
      rw [show a + ((d + 1 : ℕ) : ℤ) = a + (d : ℤ) + 1 by omega]
      exact h₁.trans h₂
  have hmono' (a b : ℤ) (hab : a ≤ b) (hb : 2 * b ≤ C) : B a ≤ B b := by
    have he : a + ((b - a).toNat : ℤ) = b := by omega
    rw [← he]
    exact hmono a (b - a).toNat (by omega)
  by_cases hy : 2 * y ≤ C
  · exact hmono' x y hxy hy
  · rw [← hsym y]
    exact hmono' x (C - y) (by omega) (by omega)

private theorem rankCount_step (cs : List ℕ) (s : ℤ) (h : 2 * s < (cs.sum : ℤ)) :
    rankCount cs s ≤ rankCount cs (s + 1) := by
  induction cs generalizing s with
  | nil =>
    have hs : s < 0 := by simp only [List.sum_nil, Nat.cast_zero] at h; omega
    simp [rankCount, show s ≠ 0 by omega]
    split <;> decide
  | cons c cs ih =>
    have hm : rankCount cs (s - (c : ℤ)) ≤ rankCount cs (s + 1) :=
      compare_left (rankCount_reflect cs) ih (by omega)
        (by simp only [List.sum_cons, Nat.cast_add] at h; omega)
    simp only [rankCount]
    rw [Finset.sum_range_succ (fun j => rankCount cs (s - (j : ℤ))) c,
        Finset.sum_range_succ' (fun j => rankCount cs (s + 1 - (j : ℤ))) c]
    have he :
        (∑ j ∈ Finset.range c, rankCount cs (s + 1 - ((j + 1 : ℕ) : ℤ))) =
        ∑ j ∈ Finset.range c, rankCount cs (s - (j : ℤ)) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      omega
    simp only [he, Nat.cast_zero, sub_zero]
    omega

private theorem compare_right (cs : List ℕ) {x y : ℤ}
    (hxy : x ≤ y) (hsum : (cs.sum : ℤ) ≤ x + y) :
    rankCount cs y ≤ rankCount cs x := by
  rw [← rankCount_reflect cs y, ← rankCount_reflect cs x]
  exact compare_left (rankCount_reflect cs) (rankCount_step cs) (by omega) (by omega)

/-- At a rank at or above the middle, any single coordinate contributes a
nonnegative imbalance against its own reflection. -/
theorem coordinate_bias (cs : List ℕ) (c : ℕ) (k : ℤ)
    (hk : (cs.sum : ℤ) + (c : ℤ) ≤ 2 * k) :
    0 ≤ ∑ j ∈ Finset.range (c + 1),
      (2 * (j : ℤ) - (c : ℤ)) * rankCount cs (k - (j : ℤ)) := by
  let f (j : ℕ) := (2 * (j : ℤ) - (c : ℤ)) * rankCount cs (k - (j : ℤ))
  have hsum (S : Finset ℕ) (he : ∀ j ∈ S, 0 ≤ f j + f (c - j)) :
      0 ≤ ∑ j ∈ S, (f j + f (c - j)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      exact add_nonneg (he j (Finset.mem_insert_self j S))
        (ih (fun x hx => he x (Finset.mem_insert_of_mem hx)))
  have hpairs : 0 ≤ ∑ j ∈ Finset.range (c + 1), (f j + f (c - j)) := by
    apply hsum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hcast : ((c - j : ℕ) : ℤ) = (c : ℤ) - (j : ℤ) :=
      Int.natCast_sub (by omega)
    dsimp only [f]
    rw [hcast]
    rw [show
      (2 * (j : ℤ) - (c : ℤ)) * rankCount cs (k - (j : ℤ)) +
        (2 * ((c : ℤ) - (j : ℤ)) - (c : ℤ)) *
          rankCount cs (k - ((c : ℤ) - (j : ℤ))) =
      (2 * (j : ℤ) - (c : ℤ)) *
        (rankCount cs (k - (j : ℤ)) - rankCount cs (k - ((c : ℤ) - (j : ℤ)))) by ring]
    by_cases h : (c : ℤ) ≤ 2 * (j : ℤ)
    · apply Int.mul_nonneg (by omega)
      exact sub_nonneg.mpr (compare_right cs (by omega) (by omega))
    · apply Int.mul_nonneg_of_nonpos_of_nonpos (by omega)
      exact sub_nonpos.mpr (compare_right cs (by omega) (by omega))
  rw [Finset.sum_add_distrib, sum_reflect] at hpairs
  change 0 ≤ ∑ j ∈ Finset.range (c + 1), f j
  omega

/-- Reflection pairs cancel in the admissible interval, leaving a strict
contribution when the total number of parts lies between `b + 1` and `a + b`. -/
theorem admissible_rank_sum_pos (C a b : ℕ) (hab : b < a)
    (hC : b < C) (hcap : C ≤ a + b) (W : ℕ → ℤ)
    (hreflect : ∀ k ≤ C, W (C - k) = -W k)
    (hpos : ∀ k ≤ C, C < 2 * k → 0 < W k) :
    0 < ∑ k ∈ Finset.range (C + 1), if k ≤ a ∧ C - k ≤ b then W k else 0 := by
  let f (k : ℕ) := if k ≤ a ∧ C - k ≤ b then W k else 0
  let v (k : ℕ) := f k + f (C - k)
  let k₀ := min a C
  have hv (k : ℕ) (hk : k ≤ C) : 0 ≤ v k := by
    have hr := hreflect k hk
    have hsub : C - (C - k) = k := by omega
    dsimp only [v, f]
    rw [hsub, hr]
    by_cases hl : k ≤ a ∧ C - k ≤ b
    · by_cases hr' : C - k ≤ a ∧ k ≤ b
      · simp [hl, hr']
      · have hhi : C < 2 * k := by omega
        simp only [if_pos hl, if_neg hr', add_zero]
        exact (hpos k hk hhi).le
    · by_cases hr' : C - k ≤ a ∧ k ≤ b
      · have hhi : C < 2 * (C - k) := by omega
        have hh := hpos (C - k) (by omega) hhi
        rw [hr] at hh
        rw [if_neg hl, if_pos hr', zero_add]
        exact hh.le
      · rw [if_neg hl, if_neg hr', zero_add]
  have hk₀ : k₀ ≤ C := min_le_right _ _
  have hkb : b < k₀ := lt_min hab hC
  have hkl : k₀ ≤ a ∧ C - k₀ ≤ b := by
    dsimp [k₀]
    omega
  have hv₀ : 0 < v k₀ := by
    have hr : ¬ (C - k₀ ≤ a ∧ C - (C - k₀) ≤ b) := by omega
    dsimp only [v, f]
    rw [if_pos hkl, if_neg hr, add_zero]
    exact hpos k₀ hk₀ (by omega)
  have hsum (S : Finset ℕ) (hS : ∀ k ∈ S, k ≤ C) : 0 ≤ ∑ k ∈ S, v k := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      rw [Finset.sum_insert hk]
      exact add_nonneg (hv k (hS k (Finset.mem_insert_self k S)))
        (ih (fun j hj => hS j (Finset.mem_insert_of_mem hj)))
  let R := Finset.range (C + 1)
  have hmem : k₀ ∈ R := Finset.mem_range.mpr (by omega)
  have hstrict : 0 < ∑ k ∈ R, v k := by
    rw [← Finset.sum_erase_add _ _ hmem]
    exact add_pos_of_nonneg_of_pos (hsum (R.erase k₀) (fun k hk => by
      have h := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
      omega)) hv₀
  change 0 < ∑ k ∈ Finset.range (C + 1), f k
  change 0 < ∑ k ∈ Finset.range (C + 1), (f k + f (C - k)) at hstrict
  rw [Finset.sum_add_distrib, sum_reflect] at hstrict
  omega

#print axioms MO486510.coordinate_bias
#print axioms MO486510.admissible_rank_sum_pos

end MO486510
