import ChainMatching

namespace MO486510.TV
open Finset
variable {m t a b : ℕ}

theorem strict_support (hm : 0 < m) (hab : b < a) :
    (∃ p ∈ pairs m t a b, b < p.1.sum) ↔ b < t ∧ t ≤ m*(a+b) := by
  constructor
  · rintro ⟨p,hp,gt⟩
    obtain ⟨x,y,e,h,k⟩ := (mem_pairs _ _ _ _ _).mp hp
    have l := mass_bounds p.1
    have r := mass_bounds p.2
    rw [x] at l
    rw [y] at r
    rw [Nat.mul_add]
    have u := Nat.mul_le_mul_left m h
    have v := Nat.mul_le_mul_left m k
    omega
  · rintro ⟨lo,hi⟩
    rw [Nat.mul_add] at hi
    have make : ∀ s n : ℕ, s ≤ m*n →
        ∃ x : List ℕ, x.length = m ∧ mass x = s ∧ x.sum = min s n := by
      intro s n h
      apply realize_mass m s _ (min_le_left _ _)
      rcases le_total s n with k|k
      · rw [min_eq_left k]
        simpa using Nat.mul_le_mul_right s hm
      · rw [min_eq_right k];exact h
    have u : a ≤ m*a := by simpa using Nat.mul_le_mul_right a hm
    obtain ⟨x,lx,hx,sx⟩ := make (min t (m*a)) a (min_le_right _ _)
    obtain ⟨y,ly,hy,sy⟩ := make (t - m*a) b (by omega)
    refine ⟨(x,y), (mem_pairs _ _ _ _ _).mpr ?_, ?_⟩
    · exact ⟨lx,ly,by change mass x + mass y = t; omega,
        sx.trans_le (min_le_right _ _),sy.trans_le (min_le_right _ _)⟩
    · change b < x.sum
      omega

def Link (b : ℕ) (p q : Pair) : Prop :=
  total p.1 p.2 = total q.1 q.2 ∧
  (p.1.sum ≤ b → q = p.swap) ∧
  (b < p.1.sum → q.1.sum = p.1.sum ∧ layer q.2 q.1 = layer p.1 p.2)

theorem commute (x y : List ℕ) : total x y = total y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons i x ih =>
    cases y with
    | nil => rfl
    | cons j y =>
      change (i+j) :: total x y = (j+i) :: total y x
      rw [Nat.add_comm i j,ih]

theorem links (hab : b < a) (p : Pair) :
    ∃ q, p ∈ pairs m t a b → q ∈ pairs m t a b ∧ Link b p q := by
  by_cases low : p.1.sum ≤ b
  · refine ⟨p.swap, fun hp => ⟨?_,commute _ _,fun _ => rfl,fun h => (not_lt.mpr low h).elim⟩⟩
    obtain ⟨l,r,e,_,k⟩ := (mem_pairs _ _ _ _ _).mp hp
    exact (mem_pairs _ _ _ _ _).mpr ⟨r,l,(Nat.add_comm _ _).trans e,k.trans hab.le,low⟩
  by_cases hp : p ∈ pairs m t a b
  · obtain ⟨l,r,e,h,k⟩ := (mem_pairs _ _ _ _ _).mp hp
    have E := l.trans r.symm
    obtain ⟨s,w⟩ := bounds p.1 p.2
    obtain ⟨u,v,lu,lv,H,Z,S,C⟩ := find_rank p.1 p.2 E p.2.sum w (by omega)
    have V : v.sum = p.1.sum := by omega
    have M := (totals (lu.trans (E.trans lv.symm))).2.symm.trans
      ((congrArg mass H).trans (totals E).2)
    refine ⟨(v,u),fun _ => ⟨(mem_pairs _ _ _ _ _).mpr
      ⟨lv.trans r,lu.trans l,(Nat.add_comm _ _).trans (M.trans e),V.trans_le h,S.trans_le k⟩,
      H.symm.trans (commute u v),fun g => (low g).elim,fun _ => ⟨V,Z⟩⟩⟩
  · exact ⟨p,fun e => (hp e).elim⟩

theorem link_inj {p r q : Pair} (hp : p ∈ pairs m t a b) (hr : r ∈ pairs m t a b)
    (x : Link b p q) (y : Link b r q) : p = r := by
  obtain ⟨l,w,_,_,k⟩ := (mem_pairs _ _ _ _ _).mp hp
  obtain ⟨L,W,_,_,K⟩ := (mem_pairs _ _ _ _ _).mp hr
  by_cases i : p.1.sum ≤ b
  · by_cases j : r.1.sum ≤ b
    · exact Prod.swap_injective ((x.2.1 i).symm.trans (y.2.1 j))
    · have u := (y.2.2 (by omega)).1
      rw [x.2.1 i] at u
      change p.2.sum = r.1.sum at u
      omega
  by_cases j : r.1.sum ≤ b
  · have u := (x.2.2 (by omega)).1
    rw [y.2.1 j] at u
    change r.2.sum = p.1.sum at u
    omega
  obtain ⟨a₁,b₁⟩ := x.2.2 (by omega)
  obtain ⟨a₂,b₂⟩ := y.2.2 (by omega)
  have d := a₁.symm.trans a₂
  have z := (ordered (l.trans w.symm) (L.trans W.symm) (x.1.trans y.1.symm)
    (b₁.symm.trans b₂) d.le).2 d
  exact Prod.ext z.1 z.2

theorem link_order {p q : Pair} (hp : p ∈ pairs m t a b) (hq : q ∈ pairs m t a b)
    (x : Link b p q) :
    List.Forall₂ (· ≤ ·) q.2 p.1 ∧ (p.1 = q.2 ↔ p.1.sum ≤ b) := by
  by_cases i : p.1.sum ≤ b
  · rw [x.2.1 i]
    refine ⟨?_,iff_of_true rfl i⟩
    change List.Forall₂ (· ≤ ·) p.1 p.1
    generalize p.1 = u
    induction u with
    | nil => exact .nil
    | cons _ _ ih => exact .cons le_rfl ih
  obtain ⟨l,w,_,_,_⟩ := (mem_pairs _ _ _ _ _).mp hp
  obtain ⟨L,W,_,_,K⟩ := (mem_pairs _ _ _ _ _).mp hq
  have eq := (commute q.2 q.1).trans x.1.symm
  refine ⟨(ordered (W.trans L.symm) (l.trans w.symm) eq
    (x.2.2 (by omega)).2 (by omega)).1,iff_of_false ?_ i⟩
  intro h
  exact i ((congrArg List.sum h).trans_le K)

/-- Theorem 3 and the agreement identity of Theorem 4, for the same
permutation. Under the componentwise inequality, unequal vectors mean
strict inequality in at least one coordinate. -/
theorem ordered_coupling (hm : 0 < m) (hab : b < a) (t : ℕ) :
    ∃ F : Pair → Pair, Set.BijOn F ↑(pairs m t a b) ↑(pairs m t a b) ∧
      (∀ p ∈ pairs m t a b, total p.1 p.2 = total (F p).1 (F p).2 ∧
        List.Forall₂ (· ≤ ·) (F p).2 p.1 ∧ (p.1 = (F p).2 ↔ p.1.sum ≤ b)) ∧
      ((∃ p ∈ pairs m t a b, p.1 ≠ (F p).2) ↔ b < t ∧ t ≤ m*(a+b)) ∧
      ((pairs m t a b).Nonempty →
        (misses (pairs m t a b) Prod.fst (fun p => (F p).2) : ℚ) /
          (pairs m t a b).card = 1 - ((pairs m t b b).card : ℚ) / (pairs m t a b).card) := by
  obtain ⟨F,h⟩ := Classical.axiomOfChoice (links (m := m) (t := t) hab)
  have maps : Set.MapsTo F ↑(pairs m t a b) ↑(pairs m t a b) :=
    fun p hp => (h p hp).1
  have inj : Set.InjOn F ↑(pairs m t a b) := by
    intro p hp r hr e
    have q := (h p hp).2
    rw [e] at q
    exact link_inj hp hr q (h r hr).2
  have ord := fun p (hp : p ∈ pairs m t a b) => link_order hp (h p hp).1 (h p hp).2
  refine ⟨F,⟨maps,inj,surjOn_of_injOn_of_card_le F maps inj le_rfl⟩,
    fun p hp => ⟨(h p hp).2.1,ord p hp⟩,?_,
    fun ne => agreement_rate hab.le ne _ (fun p hp => (ord p hp).2)⟩
  rw [← strict_support (t := t) hm hab]
  apply exists_congr
  intro p
  by_cases hp : p ∈ pairs m t a b
  · simp only [hp,true_and,Ne,(ord p hp).2,not_le]
  · simp [hp]

#print axioms ordered_coupling
end MO486510.TV
