import RecoveryLayer

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


namespace Flag
variable {E I : Type} [Field E] [Algebra ℚ E] {l r : ℕ}
    {x : Fin l → Fin r → E} (F : Flag x I)

abbrev Directions (i : Fin l) := {t : I // i ≤ F.row t}
def op (i : Fin l) (t : F.Directions i) := F.frame.D t.val

lemma op_change {i : Fin l} {a : E} (h : F.Local i a) (t : F.Directions i) :
    F.Change i a (F.op i t a / a) := by
  rcases t.property.eq_or_lt with he|hl
  · exact Or.inr ⟨t.val,he.symm,rfl⟩
  · exact Or.inl (by rw [op,h _ hl,zero_div])

lemma jet_composition (D : Derivation ℚ E E) (v a : E) (ha : a ≠ 0) :
    D v / a = (D (v/a) / (v/a)) * (v/a) + (v/a) * (D a / a) := by
  have he : D (v/a) / (v/a) * (v/a) = D (v/a) := by
    by_cases h : v/a = 0
    · rw [h,mul_zero,map_zero]
    exact div_mul_cancel₀ _ h
  rw [he,Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

lemma jet_cost [CharZero E] (i : Fin l) (j : Fin r) (hx : x i j ≠ 0) (w : List (F.Directions i)) :
    F.Layer i (3*w.length) (Jet.normalized (F.op i) (x i) w j) := by
  induction w with
  | nil =>
    unfold Jet.normalized
    rw [Jet.value,div_self hx]
    exact basic_one
  | cons t w ih =>
    let a := Jet.normalized (F.op i) (x i) w j
    let D := F.op i t
    have ha : F.Layer i (3*w.length) a := ih
    have hd := ha.logDer (F.op_change ha.locality t)
    have hx' : F.Layer i 0 (D (x i j) / x i j) :=
      Or.inr (Or.inr ⟨j,F.op_change (F.local_entry i j) t⟩)
    have hstep := (hd.mul ha.next).add (ha.next.mul (hx'.mono (Nat.zero_le _)))
    have hk : 3*(t::w).length = 3*w.length+1+1+1 := by simp; omega
    rw [hk]
    change F.Layer i _ (D (Jet.value (F.op i) (x i j) w) / x i j)
    rw [jet_composition D _ _ hx]
    exact hstep

def depth (r : ℕ) := detDepth r (3*r) + 1

theorem recover [CharZero E] [Fintype I] (i : Fin l) (hx : ∀ j, x i j ≠ 0)
    (hs : ∑ j, x i j = 1) (hf : Free (earlier x i) (x i)) (j : Fin r) :
    F.Layer i (depth r) (x i j) := by
  have hi : Jet.Independent (F.op i) (x i) := by
    intro c hc
    exact hf c (fun k => F.constant_before i _ fun t ht => hc ⟨t,ht⟩ k)
  obtain ⟨w,hw,hm⟩ := Jet.full (F.op i) (x i) hi hx
  let M := Jet.coeffs (F.op i) (x i) w
  have hM (a b : Fin r) : F.Layer i (3*r) (M a b) :=
    (F.jet_cost i b (hx b) (w a)).mono (Nat.mul_le_mul_left 3 (hw a))
  have hM' (a b : Fin r) :
      F.Layer i (3*r) ((M.updateCol j (Jet.rhs E w)) a b) := by
    rw [Matrix.updateCol_apply]
    split
    · unfold Jet.rhs
      split
      · exact basic_one
      · exact basic_zero
    · exact hM _ _
  rw [Jet.recover (x i) hm (Jet.system (F.op i) (x i) hx hs w) j]
  exact (layer_det hM').div (layer_det hM)

end Flag

end
end Erdos52.Cover
