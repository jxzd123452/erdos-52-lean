module

public import OperatorStage

@[expose] public section

open Finset Filter OAI.NumberTheory.Vojta.Geometry
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section


variable {S E J : Type} [Field E] {u : Ultrafilter S}
    {φ : E →+* Germ (u : Filter S) ℚ} {a b : E} {g h : S → ℚ}

def Rep (φ : E →+* Germ (u : Filter S) ℚ) (a : E) (g : S → ℚ) := φ a = (g : Germ (u : Filter S) ℚ)

namespace Rep

lemma one (φ : E →+* Germ (u : Filter S) ℚ) : Rep φ 1 (fun _ => 1) := map_one φ

lemma rat [Algebra ℚ E] (φ : E →+* Germ (u : Filter S) ℚ) (q : ℚ) :
    Rep φ (algebraMap ℚ E q) (fun _ => q) := by
  have he : φ.comp (algebraMap ℚ E) =
      (Germ.coeRingHom (u : Filter S)).comp (Pi.constRingHom S ℚ) := Subsingleton.elim _ _
  exact DFunLike.congr_fun he q

lemma mul (f : Rep φ a g) (f' : Rep φ b h) : Rep φ (a*b) (fun t => g t * h t) := by
  unfold Rep at *
  rw [map_mul,f,f']
  rfl

lemma div (f : Rep φ a g) (f' : Rep φ b h) : Rep φ (a/b) (fun t => g t / h t) := by
  unfold Rep at *
  rw [map_div₀,f,f']
  rfl

lemma power (f : Rep φ a g) (m : ℤ) : Rep φ (a^m) (fun t => g t ^ m) := by
  unfold Rep at *
  rw [map_zpow₀,f]
  rfl

lemma prod [Fintype J] {x : J → E} {y : S → J → ℚ}
    (f : ∀ i, Rep φ (x i) (fun t => y t i)) :
    Rep φ (∏ i, x i) (fun t => ∏ i, y t i) := by
  have h1 (i : J) : φ (x i) = Germ.coeRingHom (u : Filter S) (fun t => y t i) := f i
  unfold Rep
  rw [map_prod]
  simp_rw [h1,← map_prod]
  have he : (∏ i, fun t => y t i) = (fun t => ∏ i, y t i) := by
    funext t
    rw [Finset.prod_apply]
  rw [he]
  rfl

lemma sum [Fintype J] {x : J → E} {y : S → J → ℚ}
    (f : ∀ i, Rep φ (x i) (fun t => y t i)) :
    Rep φ (∑ i, x i) (fun t => ∑ i, y t i) := by
  have h1 (i : J) : φ (x i) = Germ.coeRingHom (u : Filter S) (fun t => y t i) := f i
  unfold Rep
  rw [map_sum]
  simp_rw [h1,← map_sum]
  have he : (∑ i, fun t => y t i) = (fun t => ∑ i, y t i) := by
    funext t
    rw [Finset.sum_apply]
  rw [he]
  rfl

lemma agree (f : Rep φ a g) (f' : Rep φ a h) :
    ∀ᶠ t in (u : Filter S), g t = h t := Germ.coe_eq.mp (Eq.trans (Eq.symm f) f')

lemma nonzero (f : Rep φ a g) (hn : a ≠ 0) :
    ∀ᶠ t in (u : Filter S), g t ≠ 0 := by
  rcases u.em (fun t => g t = 0) with h|h
  · exact False.elim ((map_ne_zero φ |>.mpr hn) (Eq.trans f (Germ.coe_eq.mpr h)))
  · exact h

end Rep

end
end Erdos52.Jacobian
