import SharedGK.Modules.Basic
import AlgebraicFPP.SphericalFixedLine
import AlgebraicFPP.AdmissibleCharacterLift
import AlgebraicFPP.CompactInCoordinates
import AlgebraicFPP.SphericalVector

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}

namespace SectionNine.CompactInduction

open RationalComodule SectionFive
variable {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
  {J : HC.{0} R.pair}

include F in
/-- Every nonzero fixed vector in a subquotient of a spherical induction
spans its full space of fixed vectors. -/
theorem subquotient_fixed_line
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hsub : J.obj.IsSubquotient X)
    (v : J.obj.V) (hv : v ≠ 0) (hfix : ∀ k, J.obj.compactAction k v = v)
    (z : J.obj.V) (hz : ∀ k, J.obj.compactAction k z = z) :
    ∃ a : ℂ, z = a • v := by
  obtain ⟨C,j,q,hj,hq⟩ := harishChandra_subquotient F.finite_multiplicities hsub
  letI := compact_semisimple R ha C
  have lift (x : J.obj.V) (hx : ∀ k, J.obj.compactAction k x = x) :
      ∃ u : C.obj.V, GK.linear q.hom u = x ∧ GK.linear j u = F.value (GK.linear j u) • F.spherical := by
    obtain ⟨u,hu,hu'⟩ := lift_character q hq (fun _ ↦ 1) x (by simpa only [one_smul] using hx)
    refine ⟨u,hu,F.fixed_line _ (fun k ↦ ?_)⟩
    rw [← GK.group,hu',one_smul]
  obtain ⟨u,hu,hu'⟩ := lift v hfix
  obtain ⟨w,hw,hw'⟩ := lift z hz
  have hne : F.value (GK.linear j u) ≠ 0 := by
    intro h
    have h0 : u = 0 := hj (hu'.trans (by rw [h,zero_smul,map_zero]))
    exact hv (by rw [← hu,h0,map_zero])
  let a := F.value (GK.linear j w) / F.value (GK.linear j u)
  have he : w = a • u := by
    apply hj
    rw [map_smul,hu',smul_smul]
    exact hw'.trans (by dsimp only [a]; rw [div_mul_cancel₀ _ hne])
  exact ⟨a,by rw [← hw,he,map_smul,hu]⟩

include F in
/-- A positive value at one fixed vector fixes the sign on the entire
trivial isotypic component of the subquotient. -/
theorem subquotient_fixed_nonneg {Γ : PairConjugation P}
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hsub : J.obj.IsSubquotient X)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hs : ∃ v : J.obj.V, (∀ k, J.obj.compactAction k v = v) ∧ 0 < (H.toForm v v).re) :
    ∀ u ∈ (trivialRationalCompactType A).isotypic (inCoordinates R J).coaction,
      0 ≤ (H.toForm u u).re := by
  obtain ⟨v,hfix,hpos⟩ := hs
  have hv : v ≠ 0 := by rintro rfl; simp at hpos
  letI := (trivialRationalCompactType A).action
  letI := (inCoordinates (P := P) R J).coaction
  obtain ⟨E,hE⟩ := compact_in_coordinates (inCoordinates (P := P) R J)
    (trivialRationalCompactType A).action
  have hle : (trivialRationalCompactType A).isotypic (inCoordinates R J).coaction ≤
      Submodule.span ℂ ({v} : Set J.obj.V) := by
    refine iSup_le fun f w hw ↦ ?_
    obtain ⟨y,rfl⟩ := hw
    have he (k : R.K) : J.obj.compactAction k (E f y) = E f y := by
      rw [← (E f).isIntertwining _ _,trivial_compact_apply]
    obtain ⟨a,ha'⟩ := F.subquotient_fixed_line ha hsub v hv hfix _ he
    rw [hE] at ha'
    exact Submodule.mem_span_singleton.mpr ⟨a,ha'.symm⟩
  intro u hu
  obtain ⟨a,ha'⟩ := Submodule.mem_span_singleton.mp (hle hu)
  rw [← ha',map_smulₛₗ H.toForm,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  change 0 ≤ (conj a * (a * H.toForm v v)).re
  rw [← mul_assoc,mul_comm (conj a),Complex.mul_conj,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (Complex.normSq_nonneg _) hpos.le

end SectionNine.CompactInduction
end ClassicalFPP
