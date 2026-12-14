import RowFlag
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.Vojta.Geometry.Foliation.Wronskian

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


/-! A divided Wronskian of uniformly bounded order.
Differentiating a relation normalized at a nonzero coefficient removes
that coefficient. Thus words of length at most r suffice independently
of the dimension of the family of derivations. -/
namespace Jet
variable {E J : Type} [Field E] [Algebra ℚ E] {r : ℕ}
    (D : J → Derivation ℚ E E) (y : Fin r → E)

def value (a : E) : List J → E
  | [] => a
  | t :: w => D t (value a w)

def Kills (c : Fin r → E) (n : ℕ) : Prop :=
  ∀ w : List J, w.length ≤ n → ∑ k, c k * value D (y k) w = 0

def Independent : Prop :=
  ∀ c : Fin r → E, (∀ j k, D j (c k) = 0) → (∑ k, c k * y k) = 0 → c = 0

lemma scaled {c : Fin r → E} {n : ℕ} (h : Kills D y c n) (a : E) :
    Kills D y (fun k => c k / a) n := by
  intro w hw
  simp_rw [div_mul_eq_mul_div,← sum_div,h w hw,zero_div]

lemma differentiated {c : Fin r → E} {n : ℕ} (h : Kills D y c (n+1)) (t : J) :
    Kills D y (fun k => D t (c k)) n := by
  intro w hw
  have he := congrArg (D t) (h w (by omega))
  rw [map_sum,map_zero] at he
  simp only [Derivation.leibniz,smul_eq_mul,sum_add_distrib] at he
  have ht : ∑ k, c k * D t (value D (y k) w) = 0 := h (t::w) (by simpa)
  rw [ht,zero_add] at he
  simpa only [mul_comm] using he

lemma short (hi : Independent D y) (S : Finset (Fin r)) (c : Fin r → E)
    (hc : ∀ j, j ∉ S → c j = 0) (h : Kills D y c S.card) : c = 0 := by
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    by_contra hn
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    change c j ≠ 0 at hj
    have hm : j ∈ S := Classical.byContradiction fun h' => hj (hc _ h')
    let b (k : Fin r) := c k / c j
    have hb : Kills D y b S.card := scaled D y h _
    have hz : b = 0 := by
      apply hi
      · intro t k
        have hs : Kills D y (fun a => D t (b a)) (S.erase j).card := by
          apply differentiated D y
          rw [card_erase_add_one hm]
          exact hb
        have he := ih (S.erase j) (erase_ssubset hm) (fun a => D t (b a)) (by
          intro a ha
          by_cases hh : a = j
          · simp [b,hh,hj]
          · have hne : a ∉ S := fun h' => ha (mem_erase.mpr ⟨hh,h'⟩)
            simp [b,hc a hne]) hs
        exact congrFun he k
      · exact hb [] (Nat.zero_le _)
    have hh := congrFun hz j
    simp [b,hj] at hh

def normalized (w : List J) (i : Fin r) := value D (y i) w / y i
def rows := {v : Fin r → E | ∃ w : List J, w.length ≤ r ∧ normalized D y w = v}

lemma spans (hi : Independent D y) (hy : ∀ k, y k ≠ 0) :
    Submodule.span E (rows D y) = ⊤ := by
  by_contra hn
  obtain ⟨f,hf,hker⟩ := (Submodule.span E (rows D y)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr hn)
  let c : Fin r → E := fun i => f (Pi.single i 1)
  have form (v : Fin r → E) : f v = ∑ i, c i * v i := by
    have h : v = ∑ i, v i • Pi.single i (1:E) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [h]
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
  have kill : Kills D y (fun i => c i / y i) (univ : Finset (Fin r)).card := by
    intro w hw
    have h : f (normalized D y w) = 0 :=
      hker (Submodule.subset_span ⟨w,by simpa using hw,rfl⟩)
    rw [form] at h
    simp only [normalized,← mul_div_assoc,div_mul_eq_mul_div] at h ⊢
    exact h
  have hz := short D y hi univ _ (by simp) kill
  apply hf
  apply LinearMap.ext
  intro v
  rw [form,LinearMap.zero_apply]
  apply sum_eq_zero
  intro i _
  have h : c i / y i = 0 := congrFun hz i
  rw [(div_eq_zero_iff.mp h).resolve_right (hy i),zero_mul]

end Jet

end
end Erdos52.Cover
