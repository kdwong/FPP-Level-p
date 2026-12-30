import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSixOddZero
import ClassicalFPP.SectionSixHermitianCartan
import ClassicalFPP.SectionSixOriginalFullRoots

/-! The Cartan involution on the standard coordinates of SO₀(2a+1,2b+1). -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem full_basis_restriction {I J H K : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup K] [Module ℂ K] (e : Basis (I ⊕ J) ℂ (Dual ℂ H))
    (b : Basis I ℂ (Dual ℂ K)) (i : K →ₗ[ℂ] H)
    (hl : ∀ p, (e (.inl p)).comp i = b p)
    (hr : ∀ z, (e (.inr z)).comp i = 0) (x : Dual ℂ H) (p : I) :
    b.repr (x.comp i) p = e.repr x (.inl p) := by
  have h : (b.coord p).comp i.dualMap = e.coord (.inl p) := by
    apply e.ext
    rintro (q | z)
    · change b.repr ((e (.inl q)).comp i) p = e.repr (e (.inl q)) (.inl p)
      simp [hl, Finsupp.single_apply]
    · change b.repr ((e (.inr z)).comp i) p = e.repr (e (.inr z)) (.inl p)
      simp [hr]
  exact LinearMap.congr_fun h x

theorem full_basis_involution {I J H K : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup K] [Module ℂ K] (e : Basis (I ⊕ J) ℂ (Dual ℂ H))
    (b : Basis I ℂ (Dual ℂ K)) (i : K →ₗ[ℂ] H) (p : H →ₗ[ℂ] K)
    (hl : ∀ q, (e (.inl q)).comp i = b q)
    (hr : ∀ z, (e (.inr z)).comp i = 0) (x : Dual ℂ H)
    (he : (∀ q, e.repr ((x.comp i).comp p) (.inl q) = b.repr (x.comp i) q) ∧
      (∀ z, e.repr ((x.comp i).comp p) (.inr z) = 0))
    (y : Dual ℂ H) (hy : y = (2 : ℂ) • (x.comp i).comp p - x) :
    (∀ q, e.repr y (.inl q) = e.repr x (.inl q)) ∧
    (∀ z, e.repr y (.inr z) = -e.repr x (.inr z)) := by
  rw [hy, map_sub, map_smul]
  constructor
  · intro q
    rw [Finsupp.sub_apply, Finsupp.smul_apply, he.1,
      full_basis_restriction e b i hl hr x q, smul_eq_mul]
    ring
  · intro z
    rw [Finsupp.sub_apply, Finsupp.smul_apply, he.2, smul_zero, zero_sub]

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]

variable [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))]
  {P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))} [ρP : P.pairCoordinates.Presentation] (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
local notation "𝓔" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD

theorem signature_theta_coordinates (x : Dual ℂ Q.C.h) :
    (∀ p, (𝓔).repr (x.comp C.thetaCartan) (.inl p) = (𝓔).repr x (.inl p)) ∧
      (∀ z, (𝓔).repr (x.comp C.thetaCartan) (.inr z) = -(𝓔).repr x (.inr z)) := by
  have hx : x.comp C.thetaCartan =
      (2 : ℂ) • (x.comp C.includeCompact).comp C.projectCompact - x := by
    ext T
    simp [BottomLayerCartan.thetaCartan]
  have hl := signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD
  have hr := signature_full_dualBasis_restrict_unpaired (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD
  have he := signature_original_full_weight_extension_coordinates
    (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD (x.comp C.includeCompact)
  exact full_basis_involution (𝓔) _ C.includeCompact C.projectCompact hl hr x he _ hx

/-- In odd--odd signature any representative of the infinitesimal
character of a Hermitian module has a zero coordinate. -/
theorem signature_odd_hermitian_zero (he : ε = 1) (hd : δ = 1)
    {X : HC.{0} ρP.pair} (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hΛ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (x : Dual ℂ Q.C.h) (hx : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter x)) :
    ∃ i, (𝓔).repr x i = 0 := by
  have ht := hermitian_central_character C h24 hX H hH Λ hΛ x hx
  obtain ⟨w, hw⟩ := (Q.C.centralCharacter_eq_iff _ _).mp ht
  have hroots := signature_original_full_root_range P hθ D Q C hD he.le hd.le
  have : IsEmpty (Fin ((ε + δ) % 2)) := by rw [he, hd]; exact Fin.isEmpty
  let z : Fin ε × Fin δ := (⟨0, by omega⟩, ⟨0, by omega⟩)
  apply odd_sign_zero Q.C.rootSystem (𝓔) hroots x (.inr z) w
  rintro (p | j)
  · rw [← hw, if_neg (by simp)]
    exact (signature_theta_coordinates hθ C hD x).1 p
  · rw [← hw, if_pos (congrArg Sum.inr (Subsingleton.elim j z))]
    exact (signature_theta_coordinates hθ C hD x).2 j

end ClassicalFPP.SectionSix
