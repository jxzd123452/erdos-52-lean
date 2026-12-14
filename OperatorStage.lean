import LogFrame

open Finset Filter OAI.NumberTheory.Vojta.Geometry
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section


namespace Selector
variable {I A E L : Type} [Fintype A] [Field E] [Algebra ℚ E] {e : A → I → ℤ}
    (s : Selector e)

def poly (t : A → E) (a : A) (S : Finset A) :=
  ∑ i, algebraMap ℚ E (s.mult a S i) * t i

lemma poly_end (t : A → E) (a : A) :
    s.poly t a univ = algebraMap ℚ E (s.mult a univ a) * t a := by
  unfold poly
  rw [sum_eq_single a]
  · intro i hi h
    rw [s.eliminated a i hi (Ne.symm h),map_zero,zero_mul]
  · simp

lemma poly_step (D : Derivation ℚ E E) {t : A → E}
    (a b : A) (S : Finset A) (hb : b ∉ S) (hne : a ≠ b)
    (hd : ∀ i, D (t i) = (e i (s.pick a b):E)*t i) :
    s.poly t a (insert b S) = D (s.poly t a S) -
      (e b (s.pick a b):E)*s.poly t a S := by
  unfold poly
  rw [map_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [D.leibniz,D.map_algebraMap,hd,smul_zero,add_zero,smul_eq_mul]
  simp only [mult,prod_insert hb,factor,ite_eq_right hne,Int.cast_sub,map_mul,map_sub,map_intCast]
  ring

lemma poly_const (D : Derivation ℚ E E) {t : A → E}
    (hd : ∀ i, D (t i) = 0) (a : A) (S : Finset A) :
    D (s.poly t a S) = 0 := by
  rw [poly,map_sum]
  apply sum_eq_zero
  intro i _
  rw [D.leibniz,D.map_algebraMap,hd,smul_zero,smul_zero,zero_add]

lemma poly_ne {t : A → E} (ht : ∀ i, t i ≠ 0)
    (D : I → Derivation ℚ E E) (hd : ∀ j i, D j (t i) = (e i j:E)*t i)
    (a : A) (S : Finset A) : s.poly t a S ≠ 0 := by
  intro hz
  have prop (T : Finset A) : s.poly t a (T ∪ S) = 0 := by
    induction T using Finset.induction_on with
    | empty => simpa using hz
    | @insert b T _ ih =>
      rw [insert_union]
      by_cases hm : b ∈ T ∪ S
      · rw [insert_eq_of_mem hm,ih]
      by_cases he : a = b
      · subst b
        have heq : s.poly t a (insert a (T ∪ S)) = s.poly t a (T ∪ S) := by
          apply sum_congr rfl
          intro i _
          simp [mult,prod_insert hm,factor]
        exact heq.trans ih
      rw [s.poly_step (D (s.pick a b)) a b _ hm he (hd _),ih,map_zero,mul_zero,sub_zero]
  have h := prop univ
  rw [show univ ∪ S = univ by ext; simp,s.poly_end] at h
  exact mul_ne_zero ((map_ne_zero _).mpr (s.mult_ne _ _)) (ht a) h

abbrev Choice (A : Type) :=
  Option {z : A × Finset A × A // z.2.2 ∉ z.2.1 ∧ z.1 ≠ z.2.2}

def ratio (t : A → E) : Choice A → E
  | none => 1
  | some ⟨(a,S,b),_⟩ => s.poly t a (insert b S) / s.poly t a S

def alter [DecidableEq I] (x : I → E) (t : A → E) : Choice A → I → E
  | none => x
  | some ⟨(a,S,b),_⟩ => fun i =>
      if i = s.pick a b then s.poly t a S / x i ^ e b i else x i

variable [Fintype I] {x : L × I → E} (F : Frame x)
    {c : A → ℚ}

include F in
lemma formal_ne (hc : ∀ a, c a ≠ 0) (k : L) (a : A) (S : Finset A) :
    s.poly (atom x e c k) a S ≠ 0 := by
  apply s.poly_ne (atom_ne e hc k · F.nz) (fun j => F.D (k,j)) _ a S
  intro j i
  simpa using F.D_atom e c k k j i

include F in
lemma ratio_ne (hc : ∀ a, c a ≠ 0) (k : L) (z : Choice A) :
    s.ratio (atom x e c k) z ≠ 0 := by
  match z with
  | none => exact one_ne_zero
  | some ⟨(a,S,b),_⟩ =>
    exact div_ne_zero (s.formal_ne F hc k _ _) (s.formal_ne F hc k _ _)

end Selector

end
end Erdos52.Jacobian
