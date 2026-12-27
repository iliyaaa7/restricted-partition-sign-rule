import TotalVariation

/-! Theorem 3. Encode a symmetric chain by its successive rectangle
layers. The tail is the old box and the head is the new coordinate. -/
namespace MO486510.TV
open Finset

def layer : List ℕ → List ℕ → List ℕ
  | i :: x, _ :: y =>
    let z := layer x y
    min i (y.sum - z.sum) :: z
  | _, _ => []

abbrev total (x y : List ℕ) := List.zipWith (· + ·) x y

theorem bounds (x y : List ℕ) :
    (layer x y).sum ≤ x.sum ∧ (layer x y).sum ≤ y.sum := by
  induction x generalizing y with
  | nil => simp [layer]
  | cons i x ih =>
    cases y with
    | nil => simp [layer]
    | cons j y =>
      have h := ih y
      simp only [layer,List.sum_cons]
      omega

theorem totals {x y : List ℕ} (e : x.length = y.length) :
    (total x y).sum = x.sum + y.sum ∧ mass (total x y) = mass x + mass y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [total,mass]
  | cons i x ih =>
    cases y with
    | nil => simp at e
    | cons j y =>
      have h := ih (y := y) (by simpa using e)
      change ((i+j) :: total x y).sum = _ ∧ mass ((i+j) :: total x y) = _
      simp only [mass,List.sum_cons]
      omega

-- Find a point at any requested rank on this chain.
theorem find_rank (x y : List ℕ) (e : x.length = y.length) (k : ℕ)
    (lo : (layer x y).sum ≤ k) (hi : k + (layer x y).sum ≤ x.sum + y.sum) :
    ∃ u v : List ℕ, u.length = x.length ∧ v.length = y.length ∧
      total u v = total x y ∧ layer u v = layer x y ∧
      u.sum = k ∧ u.sum + v.sum = x.sum + y.sum := by
  induction x generalizing y k with
  | nil =>
    cases y with
    | nil => simp [layer] at hi; exact ⟨[],[],rfl,rfl,rfl,rfl,by simpa using hi.symm,rfl⟩
    | cons => simp at e
  | cons i x ih =>
    cases y with
    | nil => simp at e
    | cons j y =>
      let r := (layer x y).sum
      let d := min i (y.sum - r)
      have hr : r ≤ x.sum ∧ r ≤ y.sum := bounds x y
      change (d :: layer x y).sum ≤ k at lo
      change k + (d :: layer x y).sum ≤ _ at hi
      simp only [List.sum_cons] at lo hi
      let q := min (k-d) (x.sum+y.sum-r-d)
      have qlo : r ≤ q := by unfold q d r at *; omega
      have qhi : q + r ≤ x.sum + y.sum := by unfold q; omega
      obtain ⟨u,v,hu,hv,ht,hl,hs,hc⟩ := ih y (by simpa using e) q qlo qhi
      let a := k-q
      let b := i+j-a
      have ab : a+b = i+j := by unfold b a q d r at *; omega
      have link : min a (v.sum - r) = d := by unfold a q d r at *; omega
      refine ⟨a::u,b::v,by simp [hu],by simp [hv],?_,?_,?_,?_⟩
      · change (a+b) :: total u v = (i+j) :: total x y
        rw [ab,ht]
      · simp only [layer,hl]
        rw [show min a (v.sum - (layer x y).sum) = min i (y.sum - (layer x y).sum) from link]
      · simp only [List.sum_cons]; unfold a q at *; omega
      · simp only [List.sum_cons]; omega

-- Along a chain both the head and the old rank increase weakly.
private theorem rect {i j u v X Y U V r : ℕ}
    (eq : i+j = u+v) (s : X+Y = U+V) (h : min i (Y-r) = min u (V-r))
    (l : r ≤ Y) (w : r ≤ V) (k : i+X ≤ u+U) :
    i ≤ u ∧ X ≤ U ∧ (i+X = u+U → i = u ∧ j = v ∧ X = U) := by omega

theorem ordered {x y u v : List ℕ} (e : x.length = y.length) (f : u.length = v.length)
    (t : total x y = total u v) (z : layer x y = layer u v) (k : x.sum ≤ u.sum) :
    List.Forall₂ (· ≤ ·) x u ∧ (x.sum = u.sum → x = u ∧ y = v) := by
  induction x generalizing y u v with
  | nil =>
    cases y <;> cases u <;> cases v <;> simp_all [total]
  | cons i x ih =>
    cases y with
    | nil => simp at e
    | cons j y =>
      cases u with
      | nil => simp [total] at t
      | cons a u =>
        cases v with
        | nil => simp at f
        | cons b v =>
          simp only [List.length_cons,Nat.succ.injEq] at e f
          change (i+j) :: total x y = (a+b) :: total u v at t
          rw [List.cons.injEq] at t
          simp only [layer,List.cons.injEq] at z
          have s := (totals e).1.symm.trans ((congrArg List.sum t.2).trans (totals f).1)
          have h := z.1
          rw [z.2] at h
          have l := (bounds x y).2
          rw [z.2] at l
          simp only [List.sum_cons] at k ⊢
          obtain ⟨ha,hx,he⟩ := rect t.1 s h l (bounds u v).2 k
          obtain ⟨p,q⟩ := ih e f t.2 z.2 hx
          refine ⟨.cons ha p,fun E => ?_⟩
          obtain ⟨rfl,rfl,w⟩ := he E
          obtain ⟨rfl,rfl⟩ := q w
          exact ⟨rfl,rfl⟩
end MO486510.TV
