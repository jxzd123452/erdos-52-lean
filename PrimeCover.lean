import CoverScale

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
variable {I E : Type} [Field E] [CharZero E] {l r : ℕ}
    {x : Fin l → Fin r → E}

variable {C : ℝ}

def primesAt (F : Family r C) (n : ℕ) := (F.pts n).biUnion primeSupp

lemma primesAt_prime (F : Family r C) (n p : ℕ) (h : p ∈ primesAt F n) : p.Prime := by
  obtain ⟨y,_,hy⟩ := mem_biUnion.mp h
  exact (mem_primeSupp.mp hy).1

lemma entry_unit (F : Family r C) {n : ℕ} {y : Point r} (hy : y ∈ F.pts n)
    (j : Fin r) (p : ℕ) (hp : p ∉ primesAt F n) : valVec (y j) p = 0 := by
  by_contra hn
  apply hp
  exact mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨j,mem_univ _,Finsupp.mem_support_iff.mpr hn⟩⟩

set_option maxHeartbeats 800000 in
lemma eliminate [Nonempty (Fin r)] (F : Family r C) (hC : 0 < C) (hr : 0 < r)
    (hl : 16 * multiplier r * C < l)
    (X : Fin l → ℕ → Point r) (hX : ∀ i n, X i n ∈ F.pts n)
    (hf : ∀ i, Free (earlier (fun j => point (X j)) i) (point (X i)))
    (hlim : Tendsto (total X) (U : Filter ℕ) atTop)
    (x : Fin l → Fin r → E) (ht : adjoin ℚ (Set.range (listEntries x)) = ⊤)
    (φ : E →ₐ[ℚ] World) (hx : ∀ i j, φ (x i j) = point (X i) j)
    (ev : E → ℕ → ℚ) (he : ∀ a, φ a = (ev a : World))
    (hh : ∀ a, ∃ B : ℝ, ∀ᶠ n in (U : Filter ℕ), height (ev a n) ≤ B * total X n) :
    False := by
  have hgen : (⊤ : IntermediateField ℚ E).FG := by
    use univ.image (listEntries x)
    simpa only [coe_image,coe_univ,Set.image_univ] using ht
  let _ : Algebra.EssFiniteType ℚ E := fg_top_iff.mp hgen
  have hpoint (i : Fin l) := point_torus (X i) (fun n => F.torus n _ (hX i n))
  have hne (i : Fin l) (j : Fin r) : x i j ≠ 0 := by
    intro h
    apply (hpoint i).1 j
    rw [← hx,h,map_zero]
  have hsum (i : Fin l) : ∑ j, x i j = 1 := by
    apply φ.injective
    rw [map_sum,map_one]
    exact (sum_congr rfl fun j _ => hx i j).trans (hpoint i).2
  have hfree (i : Fin l) : Free (earlier x i) (x i) := by
    apply Free.pull φ x i
    have heq : (fun j k => φ (x j k)) = (fun j => point (X j)) := funext fun j => funext (hx j)
    rw [heq]
    simpa only [hx] using hf i
  have hv : ∀ᶠ n in (U : Filter ℕ), ∀ i j, ev (x i j) n = X i n j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    exact Germ.coe_eq.mp ((he (x i j)).symm.trans (hx i j))
  let D : Scene x := {
    φ := φ.toRingHom
    ev := ev
    P := primesAt F
    H := total X
    rep := he
    primes := primesAt_prime F
    lim := hlim
    moderate := hh
    units := by
      filter_upwards [hv] with n hn i j p hp
      rw [hn]
      exact entry_unit F (hX i n) j p hp
  }
  apply D.incompatible hC hr hl ht hne hsum hfree
  · filter_upwards [hv] with n hn
    change (∑ i, (1 + ∑ j, height (X i n j))) =
      (l:ℝ) + ∑ j, ∑ i, height (ev (x i j) n)
    simp_rw [hn]
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sum_comm]
  · intro n
    change (l:ℝ)*weight (primesAt F n) ≤ 2*C*total X n
    rw [weight_eq]
    exact support_cost F hC X hX n

set_option maxHeartbeats 1000000 in
theorem impossible (F : Family r C) (hr : 2 ≤ r) (hC : 0 < C) : False := by
  have hr' : 0 < r := by omega
  let _ : Nonempty (Fin r) := ⟨⟨0,hr'⟩⟩
  obtain ⟨l,hl⟩ := exists_nat_gt (16 * multiplier r * C)
  have hL : 0 < l := Nat.cast_pos (α := ℝ) |>.mp
    (lt_trans (mul_pos (mul_pos (by norm_num) (multiplier_pos hr')) hC) hl)
  obtain ⟨X,hX,hf⟩ := select_rows F l
  have hlim := total_tends F hr X hX hf ⟨0,hL⟩
  let g := listEntries (fun i => point (X i))
  let K := adjoin ℚ (Set.range g)
  let x (i : Fin l) (j : Fin r) : K :=
    ⟨point (X i) j,subset_adjoin _ _ (Set.mem_range_self (toLex (i,j)))⟩
  have hm (k : Fin l ×ₗ Fin r) : ModerateGerm U (total X) (g k) := by
    refine ⟨fun n => X (ofLex k).1 n (ofLex k).2,rfl,1,Eventually.of_forall fun n => ?_⟩
    rw [one_mul]
    exact coord_le X _ _ _
  choose ev he hh using fun a : K => field_small (total X) hlim g hm a.property
  have ht : adjoin ℚ (Set.range (listEntries x)) = ⊤ := subfield_generators g
  exact eliminate F hC hr' hl X hX hf hlim x ht K.val (fun _ _ => rfl) ev he hh

theorem covering : CommonPrimeSupportGeneralPosition := by
  by_contra h
  obtain ⟨r,C,hr,hC,⟨F⟩⟩ := obstruction h
  exact impossible F hr hC

end
end Erdos52.Cover
