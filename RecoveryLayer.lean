import JetSystem

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


namespace Flag
variable {E I : Type} [Field E] [Algebra ℚ E] {l r : ℕ}
    {x : Fin l → Fin r → E} (F : Flag x I)

/-! A uniform bound on the number of arithmetic and logarithmic
differentiation steps needed to recover a coordinate, independent
of the number of rows or the number of differential directions. -/

def Local (i : Fin l) (y : E) := ∀ t, i < F.row t → F.frame.D t y = 0
def Change (i : Fin l) (a b : E) := b = 0 ∨ ∃ t, F.row t = i ∧ b = F.frame.D t a / a

def Combine (i : Fin l) (a b z : E) :=
  z = a ∨ z = a+b ∨ z = a-b ∨ z = a*b ∨ z = a/b ∨ F.Change i a z

def Layer (i : Fin l) : ℕ → E → Prop
  | 0, z => z = 0 ∨ z = 1 ∨ ∃ k, F.Change i (x i k) z
  | n+1, z => ∃ a b, Layer i n a ∧ Layer i n b ∧ F.Combine i a b z

variable {F} {i : Fin l} {a b : E} {n m : ℕ}

lemma Layer.next (h : F.Layer i n a) : F.Layer i (n+1) a :=
  ⟨a,a,h,h,Or.inl rfl⟩

lemma Layer.mono (h : F.Layer i n a) (hm : n ≤ m) : F.Layer i m a := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.next

lemma basic_zero : F.Layer i n 0 :=
  Layer.mono (n := 0) (by simp [Layer]) (Nat.zero_le _)

lemma basic_one : F.Layer i n 1 :=
  Layer.mono (n := 0) (by simp [Layer]) (Nat.zero_le _)

lemma Layer.add (ha : F.Layer i n a) (hb : F.Layer i n b) : F.Layer i (n+1) (a+b) :=
  ⟨a,b,ha,hb,Or.inr (Or.inl rfl)⟩
lemma Layer.sub (ha : F.Layer i n a) (hb : F.Layer i n b) : F.Layer i (n+1) (a-b) :=
  ⟨a,b,ha,hb,Or.inr (Or.inr (Or.inl rfl))⟩
lemma Layer.mul (ha : F.Layer i n a) (hb : F.Layer i n b) : F.Layer i (n+1) (a*b) :=
  ⟨a,b,ha,hb,Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
lemma Layer.div (ha : F.Layer i n a) (hb : F.Layer i n b) : F.Layer i (n+1) (a/b) :=
  ⟨a,b,ha,hb,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
lemma Layer.logDer (ha : F.Layer i n a) (h : F.Change i a b) : F.Layer i (n+1) b :=
  ⟨a,a,ha,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩

lemma local_entry (F : Flag x I) (i : Fin l) (k : Fin r) : F.Local i (x i k) :=
  fun t ht => F.lower t i k ht

lemma local_change [CharZero E] (ha : F.Local i a) (h : F.Change i a b) : F.Local i b := by
  intro t ht
  rcases h with rfl|⟨s,_,rfl⟩
  · rw [map_zero]
  rw [Derivation.leibniz_div,F.commute t s,ha t ht]
  simp

lemma Layer.locality [CharZero E] (h : F.Layer i n a) : F.Local i a := by
  induction n generalizing a with
  | zero =>
    rcases h with rfl|rfl|⟨k,hk⟩
    · exact fun _ _ => map_zero _
    · intro t _; simp
    · exact local_change (F.local_entry _ _) hk
  | succ n ih =>
    obtain ⟨u,v,hu,hv,h⟩ := h
    intro t ht
    have h1 := ih hu t ht
    have h2 := ih hv t ht
    rcases h with rfl|rfl|rfl|rfl|rfl|h
    · exact h1
    · rw [map_add,h1,h2,zero_add]
    · rw [map_sub,h1,h2,sub_zero]
    · rw [Derivation.leibniz,h1,h2]; simp
    · rw [Derivation.leibniz_div,h1,h2]; simp
    · exact local_change (ih hu) h t ht

lemma layer_prod {J : Type} {y : J → E} (S : Finset J) (h : ∀ j, F.Layer i n (y j)) :
    F.Layer i (n+S.card) (∏ j ∈ S, y j) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact basic_one
  | @insert j S hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,← Nat.add_assoc]
    exact ((h j).mono (Nat.le_add_right _ _)).mul ih

lemma layer_sum {J : Type} {y : J → E} (S : Finset J) (h : ∀ j, F.Layer i n (y j)) :
    F.Layer i (n+S.card) (∑ j ∈ S, y j) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact basic_zero
  | @insert j S hj ih =>
    rw [sum_insert hj,card_insert_of_notMem hj,← Nat.add_assoc]
    exact ((h j).mono (Nat.le_add_right _ _)).add ih

def detDepth (r n : ℕ) := n + r + 1 + Fintype.card (Equiv.Perm (Fin r))

lemma layer_det {M : Matrix (Fin r) (Fin r) E} (h : ∀ j k, F.Layer i n (M j k)) :
    F.Layer i (detDepth r n) M.det := by
  rw [Matrix.det_apply,detDepth,← Finset.card_univ]
  apply layer_sum
  intro σ
  have hp := layer_prod univ (fun k => h (σ k) k)
  rw [card_univ,Fintype.card_fin] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
  · rw [he,one_smul]; exact hp.next
  · rw [he]
    simpa [Units.smul_def] using (basic_zero.sub hp)

end Flag

end
end Erdos52.Cover
