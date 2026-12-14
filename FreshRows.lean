import Fresh

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


variable {r l : ℕ} {E : Type} [Field E] [Algebra ℚ E] {C : ℝ}

def earlier (x : Fin l → Fin r → E) (i : Fin l) : Set E :=
  {z | ∃ j, j < i ∧ ∃ k, x j k = z}

lemma Free.restrict {T T' : Set E} {x : Fin r → E} (h : Free T x) (hs : T' ⊆ T) :
    Free T' x := fun c hc => h c (fun j => acl_mono (adjoin.mono _ _ _ hs) (hc j))

lemma select_rows (F : Family r C) (l : ℕ) :
    ∃ X : Fin l → ℕ → Point r, (∀ i n, X i n ∈ F.pts n) ∧
      ∀ i, Free (earlier (fun j => point (X j)) i) (point (X i)) := by
  induction l with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ l ih =>
    obtain ⟨X,hX,hf⟩ := ih
    let f (z : Fin l × Fin r) := point (X z.1) z.2
    obtain ⟨x,hx,hnew⟩ := fresh F (Set.countable_range f)
    let Y : Fin (l+1) → ℕ → Point r := Fin.snoc X x
    have hlast : Y (Fin.last l) = x := Fin.snoc_last ..
    have hcast (i : Fin l) : Y i.castSucc = X i := Fin.snoc_castSucc ..
    refine ⟨Y,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rw [hlast]; exact hx
      | cast j => rw [hcast]; exact hX j
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [hlast]
      apply hnew.restrict
      rintro _ ⟨j,hj,k,rfl⟩
      cases j using Fin.lastCases with
      | last => exact (lt_irrefl _ hj).elim
      | cast j => exact ⟨(j,k),by simp only [hcast,f]⟩
    | cast i =>
      rw [hcast]
      apply (hf i).restrict
      rintro _ ⟨j,hj,k,rfl⟩
      cases j using Fin.lastCases with
      | last => exact ((Fin.le_last _).not_gt hj).elim
      | cast j => exact ⟨j,Fin.castSucc_lt_castSucc_iff.mp hj,k,by simp only [hcast]⟩

lemma Free.pull {K : Type} [Field K] [Algebra ℚ K] (f : E →ₐ[ℚ] K)
    (x : Fin l → Fin r → E) (i : Fin l)
    (h : Free (earlier (fun j k => f (x j k)) i) (fun k => f (x i k))) :
    Free (earlier x i) (x i) := by
  intro c hc hs
  have hs' : ∑ j, f (c j) * f (x i j) = 0 := by
    simp_rw [← map_mul,← map_sum,hs,map_zero]
  have he : f '' earlier x i = earlier (fun j k => f (x j k)) i := by
    ext z
    exact ⟨by rintro ⟨_,⟨j,hj,k,rfl⟩,rfl⟩; exact ⟨j,hj,k,rfl⟩,
      by rintro ⟨j,hj,k,rfl⟩; exact ⟨_,⟨j,hj,k,rfl⟩,rfl⟩⟩
  have hf := h (fun j => f (c j)) (fun j => by
    rw [← he,← adjoin_map]
    exact (map_mem_acl f).mpr (hc j)) hs'
  funext j
  exact (map_eq_zero_iff f f.injective).mp (congrFun hf j)

lemma point_torus (x : ℕ → Point r) (ht : ∀ n, InHyperplaneTorus (x n)) :
    (∀ j, point x j ≠ 0) ∧ ∑ j, point x j = 1 := by
  constructor
  · intro j hz
    have hh : ∀ᶠ n in (U : Filter ℕ), x n j = 0 := Germ.coe_eq.mp hz
    obtain ⟨n,hn⟩ := hh.exists
    exact (ht n).1 j hn
  · let φ := RingHom.id World
    have hh : Rep φ (∑ j, point x j) (fun n => ∑ j, x n j) :=
      Rep.sum (y := x) (fun _ => rfl)
    have he : (fun n => ∑ j, x n j) = (fun _ : ℕ => (1:ℚ)) := funext fun n => (ht n).2
    rw [he] at hh
    exact hh

end
end Erdos52.Cover
