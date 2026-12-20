import ClassicalFPP.SectionFiveQuaternionicOrdinaryLevi
import ClassicalFPP.AdjointGradingLeviDecomposition
import ClassicalFPP.RationalComplementProjection

/-! Rational equivariance of the actual ordinary Levi projection. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "S" => quaternionicResidualSplitElement s m d
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] S
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "u" => quaternionicResidualOrdinaryRadical s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "K" => quaternionicLieCentralizerAmbientPair (s + m) s H
local notation "X" => quaternionicResidualOrdinaryAdjointModule s m d
local notation "hH" => quaternionicLieCentralizerAmbientPair_fixes (s + m) s H
local notation "Q" => quaternionicResidualOrdinaryParabolicPair s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "π" => quaternionicResidualOrdinaryLeviProjection s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : Module.Flat ℂ B := by
  letI : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
  exact Module.Flat.of_free

private theorem split_span : (⨆ z : ℂ, (LieAlgebra.ad ℂ G H).eigenspace z) = ⊤ := by
  apply top_unique
  rw [← quaternionicResidualSplit_real_eigenspaces_eq_top s m d]
  exact iSup_le fun r ↦ le_iSup (fun z : ℂ ↦ (LieAlgebra.ad ℂ G H).eigenspace z) (r : ℂ)

private theorem split_real : ∀ z : ℂ, ∀ v : G, v ≠ 0 → ⁅H, v⁆ = z • v → z.im = 0 :=
  (P).split_adjoint_eigenvalue_real S (quaternionicResidualSplitElement_theta s m d)

theorem quaternionicResidualOrdinaryRadical_eigenspaces :
    (u).toSubmodule = ⨆ r : ℝ, ⨆ (_ : 0 < r),
      (LieAlgebra.ad ℂ G H).eigenspace (r : ℂ) :=
  adjointGradingRadical_toSubmodule H (split_span s m d) (split_real s m d)

theorem quaternionicResidualOrdinaryRadical_le_parabolic : u ≤ q :=
  adjointGradingRadical_le_nonnegative H (split_span s m d) (split_real s m d)

theorem quaternionicResidualOrdinary_exists_split (v : q) :
    ∃ (z : L) (w : u), v.val = z.val + w.val :=
  adjointGradingLevi_exists_split H (split_span s m d) (split_real s m d) v

/-- The actual positive radical is rational under the full compact centralizer. -/
def quaternionicResidualOrdinaryRadicalSubcomodule :
    letI := (K).adjoint
    TauCeti.Subcomodule ℂ B G := by
  letI := (K).adjoint
  letI := (X).coaction
  let U := ⨆ a : {a : ℝ // 0 < a},
    OrdinaryInduction.fixedActionEigenspace X H hH (a.val : ℂ)
  have hU : U.toSubmodule = (u).toSubmodule := by
    rw [quaternionicResidualOrdinaryRadical_eigenspaces]
    simp only [U, TauCeti.Subcomodule.iSup_toSubmodule, iSup_subtype]
    congr 1
    funext r
    congr 1
    funext hr
    ext v
    exact (OrdinaryInduction.mem_fixedActionEigenspace X H hH (r : ℂ) v).trans
      Module.End.mem_eigenspace_iff.symm
  refine TauCeti.Subcomodule.ofSubmodule (u).toSubmodule ?_
  rw [← hU]
  exact fun _ hv ↦ U.coact_mem hv

/-- The actual root projection respects the rational compact action because
its zero and positive summands are rationally invariant. -/
theorem quaternionicResidualOrdinaryLeviProjection_adjoint :
    ((π).toLinearMap.rTensor B).comp (Q).adjoint.coact =
      (M).adjoint.coact.comp (π).toLinearMap := by
  have hsplit : ∀ v : q, ∃ (z : L) (w : u), v.val = z.val + w.val :=
    quaternionicResidualOrdinary_exists_split s m d
  letI := (K).adjoint
  let U := quaternionicResidualOrdinaryRadicalSubcomodule s m d
  let V := quaternionicResidualOrdinaryParabolicSubcomodule s m d
  let W := quaternionicResidualOrdinaryLeviSubcomodule s m d
  letI := (Q).adjoint
  letI := (M).adjoint
  letI : TauCeti.Comodule ℂ B u := U.instComodule
  let j : TauCeti.Comodule.Hom ℂ B L q :=
    W.subtype.codRestrict V (fun z ↦ adjointCentralizer_le_nonnegative H z.property)
  let k : TauCeti.Comodule.Hom ℂ B u q := U.subtype.codRestrict V
    (fun v ↦ quaternionicResidualOrdinaryRadical_le_parabolic s m d v.property)
  apply projection_equivariant_of_complement (Q).adjoint (M).adjoint U.instComodule
    j.toLinearMap k.toLinearMap (π).toLinearMap j.map_coact k.map_coact
  · apply LinearMap.ext
    intro z
    exact quaternionicResidualOrdinaryLeviProjection_left s m d z
  · apply LinearMap.ext
    intro v
    exact (quaternionicResidualOrdinaryLeviProjection_kernel s m d (k v)).mpr v.property
  · change ∀ v : q, ∃ z : L, ∃ w : u, v = j z + k w
    intro v
    obtain ⟨z, w, he⟩ := hsplit v
    exact ⟨z, w, Subtype.ext he⟩

theorem quaternionicResidualOrdinaryLeviProjection_inclusion :
    (π).comp (Q).inclusion = (M).inclusion := by
  apply LieHom.ext
  intro D
  exact quaternionicResidualOrdinaryLeviProjection_left s m d ((M).inclusion D)

end ClassicalFPP.SectionFive
