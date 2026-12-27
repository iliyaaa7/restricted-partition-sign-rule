import MO486510
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

/-!
Theorem 4 of the manuscript. Work directly with pairs of multiplicity
vectors. The finite event characterization avoids measure theory.
The permutation below maximizes agreement. It is not the ordered
chain matching from Theorem 3.
-/
namespace MO486510.TV
open Finset
abbrev Pair := List ℕ × List ℕ

def pairs (m t a b : ℕ) : Finset Pair :=
  ((vectors t m) ×ˢ (vectors t m)).filter fun p =>
    mass p.1 + mass p.2 = t ∧ p.1.sum ≤ a ∧ p.2.sum ≤ b

theorem mem_pairs (m t a b : ℕ) (p : Pair) :
    p ∈ pairs m t a b ↔ p.1.length = m ∧ p.2.length = m ∧
    mass p.1 + mass p.2 = t ∧ p.1.sum ≤ a ∧ p.2.sum ≤ b := by
  simp only [pairs, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    exact ⟨vector_length x, vector_length y,h⟩
  · rintro ⟨x,y,h,u,v⟩
    have hx := (mass_bounds p.1).1
    have hy := (mass_bounds p.2).1
    exact ⟨⟨x ▸ vector_mem p.1 t (by omega),y ▸ vector_mem p.2 t (by omega)⟩,h,u,v⟩

def matchPair (b : ℕ) (p : Pair) : Pair :=
  if p.1.sum ≤ b ∧ p.2.sum ≤ b then p.swap else p

theorem invol (b : ℕ) (p : Pair) : matchPair b (matchPair b p) = p := by
  by_cases h : p.1.sum ≤ b ∧ p.2.sum ≤ b
  · simp [matchPair,h.1,h.2]
  · simp [matchPair,h]

variable {m t a b : ℕ}

theorem closed (h : b ≤ a) {p : Pair} (hp : p ∈ pairs m t a b) :
    matchPair b p ∈ pairs m t a b := by
  unfold matchPair
  split
  · rw [mem_pairs] at hp ⊢
    simp only [Prod.fst_swap,Prod.snd_swap]
    exact ⟨hp.2.1,hp.1,by omega,by omega,by omega⟩
  · exact hp

theorem agrees {p : Pair} (hp : p ∈ pairs m t a b) :
    p.1 = (matchPair b p).2 ↔ p.1.sum ≤ b := by
  have hr := ((mem_pairs _ _ _ _ _).mp hp).2.2.2.2
  by_cases hl : p.1.sum ≤ b
  · simp [matchPair,hl,hr]
  · have ne : p.1 ≠ p.2 := fun e => hl (e.symm ▸ hr)
    simp [matchPair,hl,ne]

open scoped Classical

noncomputable def hits (s : Finset Pair) (f : Pair → List ℕ) (B : Set (List ℕ)) :=
  (s.filter fun p => f p ∈ B).card

theorem same_right (h : b ≤ a) (B : Set (List ℕ)) :
    hits (pairs m t a b) (fun p => (matchPair b p).2) B =
      hits (pairs m t a b) Prod.snd B := by
  unfold hits
  apply card_bij (fun p _ => matchPair b p)
  · intro p hp
    exact mem_filter.mpr ⟨closed h (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  · intro p _ q _ e
    simpa only [invol] using congrArg (matchPair b) e
  · intro p hp
    refine ⟨matchPair b p,mem_filter.mpr ⟨closed h (mem_filter.mp hp).1,?_⟩,invol b p⟩
    simp only [invol]
    exact (mem_filter.mp hp).2

def misses (s : Finset Pair) (f g : Pair → List ℕ) :=
  (s.filter fun p => f p ≠ g p).card

theorem gap (s : Finset Pair) (f g : Pair → List ℕ) (B : Set (List ℕ)) :
    hits s f B ≤ hits s g B + misses s f g := by
  unfold hits misses
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p hp
  obtain ⟨u,v⟩ := mem_filter.mp hp
  by_cases e : f p = g p
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨u,e ▸ v⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨u,e⟩))

theorem mismatch_count (h : b ≤ a) (G : Pair → List ℕ)
    (e : ∀ p ∈ pairs m t a b, p.1 = G p ↔ p.1.sum ≤ b) :
    (pairs m t b b).card + misses (pairs m t a b) Prod.fst G =
    (pairs m t a b).card := by
  have eq : ((pairs m t a b).filter fun p => p.1 = G p) = pairs m t b b := by
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨hp,he⟩
      have hl := (e p hp).mp he
      rw [mem_pairs] at hp ⊢
      exact ⟨hp.1,hp.2.1,hp.2.2.1,hl,hp.2.2.2.2⟩
    · intro hp
      have u := (mem_pairs _ _ _ _ _).mp hp
      have v : p ∈ pairs m t a b := (mem_pairs _ _ _ _ _).mpr
        ⟨u.1,u.2.1,u.2.2.1,le_trans u.2.2.2.1 h,u.2.2.2.2⟩
      exact ⟨v,(e p v).mpr u.2.2.2.1⟩
  rw [← eq]
  exact card_filter_add_card_filter_not (fun p => p.1 = G p)

noncomputable def discrepancy (s : Finset Pair) (B : Set (List ℕ)) : ℚ :=
  |(hits s Prod.fst B : ℚ) / s.card - (hits s Prod.snd B : ℚ) / s.card|

theorem maximal (h : b ≤ a) (ne : (pairs m t a b).Nonempty) :
    IsGreatest (Set.range (discrepancy (pairs m t a b)))
      (1 - ((pairs m t b b).card : ℚ) / (pairs m t a b).card) ∧
    (misses (pairs m t a b) Prod.fst (fun p => (matchPair b p).2) : ℚ) /
      (pairs m t a b).card = 1 - ((pairs m t b b).card : ℚ) / (pairs m t a b).card := by
  let s := pairs m t a b
  let G := fun p => (matchPair b p).2
  let d := misses s Prod.fst G
  have pos : (0 : ℚ) < s.card := by exact_mod_cast card_pos.mpr ne
  have add : (pairs m t b b).card + d = s.card :=
    mismatch_count h G (fun _ hp => agrees hp)
  have frac : (d : ℚ) / s.card = 1 - ((pairs m t b b).card : ℚ) / s.card := by
    have u : ((pairs m t b b).card : ℚ) + d = s.card := by exact_mod_cast add
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, u, div_self pos.ne']
  refine ⟨?_,frac⟩
  rw [← frac]
  constructor
  · refine ⟨{x | b < x.sum},?_⟩
    have left : hits s Prod.fst {x | b < x.sum} = d := by
      unfold hits
      change _ = (s.filter fun p => p.1 ≠ G p).card
      congr 1
      ext p
      simp only [mem_filter,Set.mem_ofPred_eq]
      by_cases hp : p ∈ s
      · simp only [hp,true_and,G,Ne,agrees hp,not_le]
      · simp [hp]
    have right : hits s Prod.snd {x | b < x.sum} = 0 := by
      unfold hits
      rw [card_eq_zero]
      ext p
      simp only [mem_filter,Set.mem_ofPred_eq,notMem_empty,iff_false]
      exact fun r => (not_lt.mpr ((mem_pairs _ _ _ _ _).mp r.1).2.2.2.2) r.2
    change discrepancy s _ = _
    rw [discrepancy,left,right,Nat.cast_zero,zero_div,sub_zero,abs_of_nonneg
      (div_nonneg (Nat.cast_nonneg _) pos.le)]
  · rintro _ ⟨B,rfl⟩
    change discrepancy s B ≤ _
    have r : hits s G B = hits s Prod.snd B := same_right h B
    have rev : misses s G Prod.fst = d := by
      simp only [d,misses,ne_comm]
    have u := gap s Prod.fst G B
    have v := gap s G Prod.fst B
    rw [r] at u
    rw [r,rev] at v
    rw [discrepancy,← sub_div,abs_div,abs_of_pos pos,div_le_div_iff_of_pos_right pos,abs_le]
    have l : (hits s Prod.snd B : ℚ) ≤ hits s Prod.fst B + (d : ℚ) := by exact_mod_cast v
    have w : (hits s Prod.fst B : ℚ) ≤ hits s Prod.snd B + (d : ℚ) := by exact_mod_cast u
    constructor
    · rw [neg_le_sub_iff_le_add]
      simpa [add_comm] using l
    · rw [sub_le_iff_le_add]
      simpa [add_comm] using w

/-- This also applies to the paper's chain permutation once its agreement
criterion is supplied. The counting identity needs no order assumption. -/
theorem agreement_rate (h : b ≤ a) (ne : (pairs m t a b).Nonempty)
    (G : Pair → List ℕ) (e : ∀ p ∈ pairs m t a b, p.1 = G p ↔ p.1.sum ≤ b) :
    (misses (pairs m t a b) Prod.fst G : ℚ) / (pairs m t a b).card =
      1 - ((pairs m t b b).card : ℚ) / (pairs m t a b).card := by
  have eq := Nat.add_left_cancel ((mismatch_count h G e).trans
    (mismatch_count (m := m) (t := t) h (fun p => (matchPair b p).2)
      (fun _ hp => agrees hp)).symm)
  rw [eq]
  exact (maximal h ne).2

/-- Any re-pairing with the same right marginal has at least as many
mismatches. In particular this covers every permutation of the sample. -/
theorem optimal (G : Pair → List ℕ)
    (law : ∀ B, hits (pairs m t a b) G B = hits (pairs m t a b) Prod.snd B) :
    misses (pairs m t a b) Prod.fst (fun p => (matchPair b p).2) ≤
    misses (pairs m t a b) Prod.fst G := by
  let B : Set (List ℕ) := {x | b < x.sum}
  have z : hits (pairs m t a b) G B = 0 := by
    rw [law]
    unfold hits
    rw [card_eq_zero]
    ext p
    simp only [mem_filter,B,Set.mem_ofPred_eq,notMem_empty,iff_false]
    exact fun r => (not_lt.mpr ((mem_pairs _ _ _ _ _).mp r.1).2.2.2.2) r.2
  have eq : hits (pairs m t a b) Prod.fst B =
      misses (pairs m t a b) Prod.fst (fun p => (matchPair b p).2) := by
    unfold hits misses
    congr 1
    ext p
    simp only [mem_filter,B,Set.mem_ofPred_eq]
    by_cases hp : p ∈ pairs m t a b
    · simp only [hp,true_and,Ne,agrees hp,not_le]
    · simp [hp]
  have u := gap (pairs m t a b) Prod.fst G B
  rw [eq,z,zero_add] at u
  exact u

#print axioms maximal
#print axioms agreement_rate
#print axioms optimal
#print axioms same_right
end MO486510.TV
