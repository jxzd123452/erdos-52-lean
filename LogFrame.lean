import GenericPort
import OAI.NumberTheory.Vojta.Geometry.Boundary.LogarithmicJacobian
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import Mathlib.LinearAlgebra.Matrix.Adjugate

open Finset Filter OAI.NumberTheory.Vojta.Geometry
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section

variable {I J L A E : Type} [Field E] [Algebra ℚ E]

open OAI.NumberTheory.Transcendence.Fields
open IntermediateField

/-! A basis of logarithmic differentials and the resulting Euler operators. -/
structure Frame (x : J → E) where
  base : Module.Basis J E Ω[E⁄ℚ]
  log_eq : ∀ i, base i = dlog ℚ (x i)
  nz : ∀ i, x i ≠ 0

lemma frame [CharZero E] {x : J → E} (h : AlgebraicIndependent ℚ x)
    (gen : adjoin ℚ (Set.range x) = ⊤) : Nonempty (Frame x) := by
  have ht : IsTranscendenceBasis ℚ x := tb_iff.mpr
    ⟨h,eq_top_iff.mpr (gen.ge.trans (le_acl _))⟩
  let u (j : J) := Units.mk0 (x j)⁻¹ (inv_ne_zero (h.ne_zero j))
  refine ⟨⟨(kaehlerBasis ht).unitsSMul u,fun j => ?_,h.ne_zero⟩⟩
  rw [Module.Basis.unitsSMul_apply,kaehlerBasis_apply]
  rfl

namespace Frame
variable {x : J → E} (F : Frame x)

def D (i : J) : Derivation ℚ E E := (F.base.coord i).compDer (KaehlerDifferential.D ℚ E)

lemma coeff (i : J) (y : E) : F.base.repr (dlog ℚ y) i = F.D i y / y := by
  rw [← Module.Basis.coord_apply,dlog,map_smul,smul_eq_mul,div_eq_inv_mul]
  rfl

lemma DX [DecidableEq J] (i j : J) : F.D i (x j) = if i = j then x j else 0 := by
  change F.base.coord i (KaehlerDifferential.D ℚ E (x j)) = _
  rw [← self_smul_dlog,← F.log_eq,map_smul,smul_eq_mul,Module.Basis.coord_apply,
    Module.Basis.repr_self,Finsupp.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h,Ne.symm h]

end Frame

lemma euler_zpow (D : Derivation ℚ E E) {z c : E} (hz : z ≠ 0) (h : D z = c*z) (m : ℤ) :
    D (z^m) = ((m:E)*c) * z^m := by
  rw [D.leibniz_zpow,h,smul_eq_mul,zsmul_eq_mul,zpow_sub₀ hz,zpow_one]
  field_simp

lemma euler_prod (D : Derivation ℚ E E) {z c : I → E} (h : ∀ i, D (z i) = c i * z i)
    (S : Finset I) : D (∏ i ∈ S, z i) = (∑ i ∈ S, c i) * ∏ i ∈ S, z i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,D.leibniz,ih,h,smul_eq_mul,smul_eq_mul]
    ring

section Atoms
variable [Fintype I] {x : L × I → E} (F : Frame x)
def atom (x : L × I → E) (e : A → I → ℤ) (c : A → ℚ) (k : L) (a : A) :=
  algebraMap ℚ E (c a) * ∏ i, x (k,i) ^ e a i

lemma atom_ne (e : A → I → ℤ) {c : A → ℚ} (hc : ∀ a, c a ≠ 0)
    (k : L) (a : A) (hx : ∀ j, x j ≠ 0) : atom x e c k a ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).mpr (hc a)) (prod_ne_zero_iff.mpr fun i _ =>
    zpow_ne_zero _ (hx (k,i)))

lemma Frame.D_atom [DecidableEq L] (e : A → I → ℤ) (c : A → ℚ)
    (j k : L) (i : I) (a : A) :
    F.D (j,i) (atom x e c k a) =
      (if j = k then (e a i:E) else 0) * atom x e c k a := by
  let b (v : I) : E := if (j,i) = (k,v) then 1 else 0
  have hd (v : I) : F.D (j,i) (x (k,v)) = b v * x (k,v) := by
    rw [F.DX]
    simp [b,ite_mul]
  have hh := euler_prod (F.D (j,i))
      (fun v => euler_zpow _ (F.nz _) (hd v) (e a v)) univ
  have hs : (∑ v, (e a v:E) * b v) = if j = k then (e a i:E) else 0 := by
    by_cases hm : j = k
    · subst j
      simp [b]
    · simp [b,hm]
  rw [hs] at hh
  rw [atom,Derivation.leibniz,hh,Derivation.map_algebraMap,smul_zero,add_zero,smul_eq_mul]
  ring
end Atoms

end
end Erdos52.Jacobian
