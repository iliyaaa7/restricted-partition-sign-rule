import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Exact sign of the restricted partition sum, MathOverflow 486510

The final theorem uses joint multiplicities and left submultiplicities.
See groups_iff, allocations_iff, partitionDifference and exact_sign.
The recurrence for rankScore gives a second proof of strictness.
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

/- For fixed joint multiplicities cs, assign each copy to one side.
At rank k each assignment has unweighted imbalance 2k - sum cs.
Giving the tail an additional unit of weight at each successive
recursive call assigns the parts their sizes 1,2,...,cs.length. -/
def rankScore : List ℕ → ℤ → ℤ
  | [], _ => 0
  | c :: cs, k => (2*k - ↑(c :: cs).sum) * rankCount (c :: cs) k +
      ∑ j ∈ Finset.range (c+1), rankScore cs (k - j)

private theorem count_nn (cs : List ℕ) (k : ℤ) : 0 ≤ rankCount cs k := by
  induction cs generalizing k with
  | nil => simp only [rankCount]; split <;> decide
  | cons c cs ih =>
    rw [rankCount]
    generalize c+1 = n
    induction n with
    | zero => simp
    | succ n h => rw [Finset.sum_range_succ]; exact add_nonneg h (ih _)

private theorem count_pos (cs : List ℕ) (k : ℤ) (l : 0 ≤ k) (h : k ≤ cs.sum) :
    0 < rankCount cs k := by
  induction cs generalizing k with
  | nil => simp at h; simp [rankCount,show k = 0 by omega]
  | cons c cs ih =>
    rw [rankCount]
    rw [List.sum_cons] at h
    let i := min c k.toNat
    have hi : i ≤ c := min_le_left _ _
    have a := ih (k-i) (by unfold i;omega) (by unfold i;omega)
    have aux (n : ℕ) : 0 ≤ ∑ j ∈ Finset.range n, rankCount cs (k - j) := by
      induction n with
      | zero => simp
      | succ n b => rw [Finset.sum_range_succ]; exact add_nonneg b (count_nn _ _)
    suffices ∀ n : ℕ, i ≤ n → 0 < ∑ j ∈ Finset.range (n+1), rankCount cs (k-j) from this c hi
    intro n hn
    induction n with
    | zero =>
      have e : i = 0 := by omega
      simpa [e] using a
    | succ n b =>
      rw [Finset.sum_range_succ]
      by_cases d : i = n+1
      · rw [d] at a;exact add_pos_of_nonneg_of_pos (aux _) a
      · exact add_pos_of_pos_of_nonneg (b (by omega)) (count_nn _ _)

private theorem score_sym (cs : List ℕ) (k : ℤ) :
    rankScore cs (cs.sum - k) = -rankScore cs k := by
  induction cs generalizing k with
  | nil => simp [rankScore]
  | cons c cs ih =>
    rw [rankScore,rankScore,rankCount_reflect]
    have h : (∑ j ∈ Finset.range (c+1), rankScore cs (↑(c :: cs).sum - k - j)) =
        -∑ j ∈ Finset.range (c+1), rankScore cs (k-j) := by
      rw [← sum_reflect c (fun j => rankScore cs (↑(c :: cs).sum - k - j)),
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i t
      have := Finset.mem_range.mp t
      rw [show (↑(c :: cs).sum : ℤ) - k - ↑(c-i) = ↑cs.sum - (k-i) by
        rw [List.sum_cons];omega,ih]
    rw [h];ring

private theorem window (cs : List ℕ)
    (ih : ∀ k : ℤ, ↑cs.sum ≤ 2*k → 0 ≤ rankScore cs k)
    (c : ℕ) (k : ℤ) (h : ↑cs.sum + (c : ℤ) ≤ 2*k) :
    0 ≤ ∑ j ∈ Finset.range (c+1), rankScore cs (k-j) := by
  induction c generalizing k with
  | zero => simpa using ih k (by omega)
  | succ c a =>
    by_cases d : ↑cs.sum + ((c+1 : ℕ) : ℤ) = 2*k
    · have e : (∑ j ∈ Finset.range (c+1+1), rankScore cs (k-j)) =
          -∑ j ∈ Finset.range (c+1+1), rankScore cs (k-j) := by
        conv => lhs; rw [← sum_reflect (c+1) (fun j => rankScore cs (k-j))]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i t
        have := Finset.mem_range.mp t
        rw [show k - ↑(c+1-i) = ↑cs.sum - (k-i) by omega,score_sym]
      omega
    · rw [Finset.sum_range_succ']
      apply add_nonneg
      · simpa only [Nat.cast_add,Nat.cast_one,← sub_sub,sub_right_comm k _ (1 : ℤ)] using
          a (k-1) (by omega)
      · simp only [Nat.cast_zero,sub_zero];exact ih k (by omega)

private theorem score_nn (cs : List ℕ) (k : ℤ) (h : ↑cs.sum ≤ 2*k) :
    0 ≤ rankScore cs k := by
  induction cs generalizing k with
  | nil => simp [rankScore]
  | cons c cs ih =>
    rw [rankScore]
    refine add_nonneg (Int.mul_nonneg (by omega) (count_nn _ _)) (window cs ih c k ?_)
    rw [List.sum_cons] at h;omega

theorem score_pos (cs : List ℕ) (k : ℕ) (u : k ≤ cs.sum) (h : cs.sum < 2*k) :
    0 < rankScore cs k := by
  cases cs with
  | nil => simp at u; simp [u] at h
  | cons c cs =>
    rw [rankScore]
    apply add_pos_of_pos_of_nonneg
    · exact Int.mul_pos (by omega) (count_pos _ _ (by omega) (by omega))
    · apply window _ (score_nn _) c
      rw [List.sum_cons] at h;omega

def blockScore (cs : List ℕ) (a b : ℕ) :=
  ∑ k ∈ Finset.range (cs.sum + 1),
    if k ≤ a ∧ cs.sum - k ≤ b then rankScore cs k else 0

theorem block_pos (cs : List ℕ) (a b : ℕ) (hab : b < a)
    (lo : b < cs.sum) (hi : cs.sum ≤ a + b) : 0 < blockScore cs a b := by
  apply admissible_rank_sum_pos cs.sum a b hab lo hi (fun k => rankScore cs k)
  · intro k t; rw [Int.natCast_sub t,score_sym]
  · exact score_pos cs

theorem block_swap (cs : List ℕ) (a b : ℕ) :
    blockScore cs b a = -blockScore cs a b := by
  unfold blockScore
  conv => lhs; rw [← sum_reflect]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have l : k ≤ cs.sum := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.sub_sub_self l,Int.natCast_sub l,score_sym]
  split <;> split <;> omega

theorem block_zero (cs : List ℕ) (a b : ℕ)
    (h : cs.sum ≤ min a b ∨ a+b < cs.sum) : blockScore cs a b = 0 := by
  rcases h with h|h
  · have g : blockScore cs a b = blockScore cs b a := by
      apply Finset.sum_congr rfl
      intro k hk
      have := Finset.mem_range.mp hk
      rw [if_pos (by omega),if_pos (by omega)]
    have := block_swap cs a b
    omega
  · apply Finset.sum_eq_zero
    intro k _
    exact if_neg (by omega)

/-- Total size of the multiset with multiplicities for parts 1 through m. -/
def mass : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + cs.sum + mass cs

theorem mass_bounds (cs : List ℕ) :
    cs.sum ≤ mass cs ∧ mass cs ≤ cs.length * cs.sum := by
  induction cs with
  | nil => simp [mass]
  | cons c cs ih =>
    simp only [mass,List.length_cons,List.sum_cons,Nat.succ_mul,Nat.mul_add]
    omega

theorem realize_mass (m S C : ℕ) (lo : C ≤ S) (hi : S ≤ m*C) :
    ∃ cs : List ℕ, cs.length = m ∧ mass cs = S ∧ cs.sum = C := by
  induction m generalizing S C with
  | zero =>
    simp at hi
    exact ⟨[],rfl,by simp [mass,hi],by simp;omega⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hi
    let D := min C (S-C)
    have b : S-C ≤ m*D := by
      by_cases e : m = 0
      · subst m; simp at hi;omega
      · have := Nat.mul_le_mul_right D (show 1 ≤ m by omega)
        rw [one_mul] at this
        unfold D at *
        rcases le_total C (S-C) with l|l
        · rw [min_eq_left l];omega
        · rw [min_eq_right l] at *;omega
    obtain ⟨cs,h,t,u⟩ := ih (S-C) D (min_le_right _ _) b
    refine ⟨(C-D)::cs,by simp [h],?_,?_⟩
    · rw [mass,u,t]; unfold D;omega
    · rw [List.sum_cons,u];unfold D;omega

def vectors (S : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m+1 => (Finset.range (S+1)).biUnion fun c => (vectors S m).image (List.cons c)

theorem vector_length {S m : ℕ} {cs : List ℕ} (h : cs ∈ vectors S m) :
    cs.length = m := by
  induction m generalizing cs with
  | zero => simp [vectors] at h; simp [h]
  | succ m ih =>
    rw [vectors,Finset.mem_biUnion] at h
    obtain ⟨c,_,u⟩ := h
    obtain ⟨xs,hx,rfl⟩ := Finset.mem_image.mp u
    simp [ih hx]

theorem vector_mem (cs : List ℕ) (S : ℕ) (h : cs.sum ≤ S) :
    cs ∈ vectors S cs.length := by
  induction cs with
  | nil => simp [vectors]
  | cons c cs ih =>
    rw [List.sum_cons] at h
    rw [List.length_cons,vectors,Finset.mem_biUnion]
    exact ⟨c,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr ⟨cs,ih (by omega),rfl⟩⟩

def groups (m S : ℕ) := (vectors S m).filter fun cs => mass cs = S

theorem groups_iff {m S : ℕ} {cs : List ℕ} :
    cs ∈ groups m S ↔ cs.length = m ∧ mass cs = S := by
  rw [groups,Finset.mem_filter]
  constructor
  · exact fun h => ⟨vector_length h.1,h.2⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨vector_mem _ _ (mass_bounds cs).1,rfl⟩

def difference (m S a b : ℕ) := ∑ cs ∈ groups m S, blockScore cs a b

theorem diff_swap (m S a b : ℕ) : difference m S b a = -difference m S a b := by
  unfold difference
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun cs _ => block_swap cs a b

private theorem strictSum {s : Finset (List ℕ)} (f : List ℕ → ℤ)
    (h : ∀ x ∈ s, 0 ≤ f x) (y : List ℕ) (t : y ∈ s) (p : 0 < f y) :
    0 < ∑ x ∈ s, f x := by
  have nn (u : Finset (List ℕ)) (g : ∀ x ∈ u, 0 ≤ f x) : 0 ≤ ∑ x ∈ u, f x := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert x u hx ih =>
      rw [Finset.sum_insert hx]
      exact add_nonneg (g x (Finset.mem_insert_self _ _))
        (ih (fun z hz => g z (Finset.mem_insert_of_mem hz)))
  rw [← Finset.add_sum_erase s f t]
  exact add_pos_of_pos_of_nonneg p (nn _ fun z hz => h z (Finset.mem_of_mem_erase hz))

theorem diff_pos (m S a b : ℕ) (hm : 0 < m) (h : b < a)
    (lo : b < S) (hi : S ≤ m*(a+b)) : 0 < difference m S a b := by
  let C := min S (a+b)
  have le : S ≤ m*C := by
    unfold C
    rcases le_total S (a+b) with l|l
    · rw [min_eq_left l]
      simpa using Nat.mul_le_mul_right S hm
    · rw [min_eq_right l];exact hi
  obtain ⟨cs,u,v,g⟩ := realize_mass m S C (min_le_left _ _) le
  apply strictSum _ _ cs (groups_iff.mpr ⟨u,v⟩)
  · apply block_pos _ _ _ h <;> unfold C at * <;> omega
  · intro xs _
    by_cases k : b < xs.sum ∧ xs.sum ≤ a+b
    · exact (block_pos xs a b h k.1 k.2).le
    · exact le_of_eq (block_zero xs a b (by omega)).symm

theorem diff_zero (m S a b : ℕ) (h : S ≤ min a b ∨ m*(a+b) < S) :
    difference m S a b = 0 := by
  apply Finset.sum_eq_zero
  intro cs t
  obtain ⟨u,v⟩ := groups_iff.mp t
  have k := mass_bounds cs
  rw [u,v] at k
  apply block_zero
  rcases h with l|l
  · exact Or.inl (k.1.trans l)
  · right
    by_contra! e
    exact l.not_ge (k.2.trans (Nat.mul_le_mul_left m e))

/-- An allocation records the left multiplicities. The right multiplicities
are the coordinatewise differences from cs. -/
def allocations : List ℕ → ℤ → Finset (List ℕ)
  | [], k => if k = 0 then {[]} else ∅
  | c :: cs, k => (Finset.range (c+1)).biUnion fun j =>
      (allocations cs (k-j)).image (List.cons j)

theorem allocations_iff (xs cs : List ℕ) (k : ℤ) :
    xs ∈ allocations cs k ↔ List.Forall₂ (· ≤ ·) xs cs ∧ (xs.sum : ℤ) = k := by
  induction cs generalizing k xs with
  | nil =>
    cases xs <;> by_cases h : k = 0 <;> simp [allocations,h,eq_comm]
  | cons c cs ih =>
    rw [allocations,Finset.mem_biUnion]
    constructor
    · rintro ⟨j,h,g⟩
      obtain ⟨ys,t,rfl⟩ := Finset.mem_image.mp g
      obtain ⟨a,b⟩ := (ih ys _).mp t
      exact ⟨.cons (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)) a,by rw [List.sum_cons];omega⟩
    · rintro ⟨a,b⟩
      cases a with
      | @cons j _ ys _ hj hy =>
        rw [List.sum_cons] at b
        exact ⟨j,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr
          ⟨ys,(ih ys _).mpr ⟨hy,by omega⟩,rfl⟩⟩

private theorem allocSum (f : List ℕ → ℤ) (c : ℕ) (cs : List ℕ) (k : ℤ) :
    (∑ xs ∈ allocations (c::cs) k, f xs) =
      ∑ j ∈ Finset.range (c+1), ∑ ys ∈ allocations cs (k-j), f (j::ys) := by
  rw [allocations,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)
  · intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro xs a b
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨_,_,e⟩ := Finset.mem_image.mp b
    exact ne (List.cons.inj e).1.symm

theorem count_eq (cs : List ℕ) (k : ℤ) :
    rankCount cs k = ∑ _ ∈ allocations cs k, (1 : ℤ) := by
  induction cs generalizing k with
  | nil => by_cases h : k = 0 <;> simp [rankCount,allocations,h]
  | cons c cs ih =>
    rw [rankCount,allocSum]
    exact Finset.sum_congr rfl fun _ _ => ih _

theorem score_eq (cs : List ℕ) (k : ℤ) :
    rankScore cs k = ∑ xs ∈ allocations cs k, (2*(mass xs : ℤ) - mass cs) := by
  induction cs generalizing k with
  | nil => by_cases h : k = 0 <;> simp [rankScore,allocations,h,mass]
  | cons c cs ih =>
    rw [rankScore,rankCount,Finset.mul_sum,← Finset.sum_add_distrib,allocSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [count_eq,Finset.mul_sum,ih,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ys t
    have := ((allocations_iff ys cs _).mp t).2
    rw [mul_one,List.sum_cons,mass,mass]
    omega

/-- The sum over all partition pairs in multiplicity coordinates.
cs is the combined partition, xs its left subpartition. -/
def partitionDifference (m S a b : ℕ) : ℤ :=
  ∑ cs ∈ groups m S, ∑ k ∈ Finset.range (cs.sum+1),
    if k ≤ a ∧ cs.sum - k ≤ b then
      ∑ xs ∈ allocations cs k, ((mass xs : ℤ) - ((S : ℤ) - mass xs))
    else 0

theorem partition_eq (m S a b : ℕ) : partitionDifference m S a b = difference m S a b := by
  apply Finset.sum_congr rfl
  intro cs h
  have e := (groups_iff.mp h).2
  apply Finset.sum_congr rfl
  intro k _
  rw [score_eq,e]
  split
  · exact Finset.sum_congr rfl fun _ _ => by omega
  · rfl

theorem exact_sign (m S a b : ℕ) (hm : 0 < m) :
    (partitionDifference m S a b).sign =
      if min a b < S ∧ S ≤ m*(a+b) then ((a : ℤ) - b).sign else 0 := by
  rw [partition_eq]
  split
  next h =>
    rcases lt_trichotomy a b with l|rfl|l
    · have d := diff_pos m S b a hm l (by omega) (by rw [Nat.add_comm];exact h.2)
      have := diff_swap m S a b
      rw [Int.sign_eq_neg_one_of_neg (by omega),Int.sign_eq_neg_one_of_neg (by omega)]
    · have := diff_swap m S a a
      rw [show difference m S a a = 0 by omega,sub_self]
    · rw [Int.sign_eq_one_of_pos (diff_pos m S a b hm l (by omega) h.2),
        Int.sign_eq_one_of_pos (by omega)]
  next h => rw [diff_zero m S a b (by omega)];rfl

#print axioms MO486510.coordinate_bias
#print axioms MO486510.admissible_rank_sum_pos
#print axioms MO486510.exact_sign
end MO486510
