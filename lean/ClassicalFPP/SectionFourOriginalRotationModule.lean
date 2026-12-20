import ClassicalFPP.SectionFourOriginalCompactRestriction
import ClassicalFPP.SectionFourCompactFactorSeparation
import ClassicalFPP.SectionFourCompactLeviPoints
import ClassicalFPP.ParabolicInflation
import ClassicalFPP.PairSubquotients
import ClassicalFPP.PairTensor

noncomputable section
open Matrix LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open ClassicalFPP.SectionSix
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ) (c : Fin r → ℝ)
local notation "L" => compactLeviCoordinateAlgebra r c
local notation "B" => ℂ ⊗[ℝ] L
local notation "Idx" => Fin r ⊕ Fin r
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "V" => (originalCompactLeviDefiningPairModule r c).V
local notation "P" => originalCompactLeviAmbientPair r c
local notation "X" => originalCompactLeviDefiningPairModule r c

local instance : IsKilling ℝ spR := Langlands.RealCoveringGroups.isKilling_sp
local instance : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
local instance : Module.Flat ℂ B := Module.Flat.of_free
local instance : TauCeti.Comodule ℂ B (X).V := (X).coaction

/-- The original signed compact rotation on the original defining space. -/
def originalCompactRotation : Module.End ℂ V :=
  Matrix.toLinAlgEquiv' ((weightedRotation c).map (algebraMap ℝ ℂ))

theorem originalCompactRotation_compact_commute (f : B →ₐ[ℂ] ℂ) :
    Commute (atPoint f (X).coaction) (originalCompactRotation r c) := by
  change atPoint f (X).coaction * originalCompactRotation r c =
    originalCompactRotation r c * atPoint f (X).coaction
  apply (LinearMap.toMatrixAlgEquiv' : Module.End ℂ V ≃ₐ[ℂ] Matrix Idx Idx ℂ).injective
  rw [map_mul, map_mul, originalCompactLeviDefiningPairModule_compact]
  rw [show LinearMap.toMatrixAlgEquiv' (originalCompactRotation r c) =
    (weightedRotation c).map (algebraMap ℝ ℂ) from
      LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _]
  change (compactLeviComplexDefiningMatrix r c).map f *
      (weightedRotation c).map (algebraMap ℝ ℂ) =
    (weightedRotation c).map (algebraMap ℝ ℂ) * (compactLeviComplexDefiningMatrix r c).map f
  let p : L →ₐ[ℝ] ℂ := (f.restrictScalars ℝ).comp Algebra.TensorProduct.includeRight
  exact (compactLeviPointMatrix_commute_rotation r c ℂ p).eq

variable (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c))

def originalCompactRotationHom :
    letI := (X).coaction
    Hom ℂ B V V := by
  letI := (X).coaction
  refine ⟨originalCompactRotation r c, ?_⟩
  apply colinear_of_algebraicPoints hB
  intro f v
  exact (LinearMap.congr_fun (originalCompactRotation_compact_commute r c f).eq v).symm

/-- The centralizer in the original complexified symplectic Lie algebra. -/
def originalRotationLeviLie : LieSubalgebra ℂ g where
  carrier := {Y | ⁅originalCompactRotation r c, (X).action Y⁆ = 0}
  zero_mem' := by
    change ⁅originalCompactRotation r c, (X).action 0⁆ = 0
    rw [map_zero, lie_zero]
  add_mem' := by
    intro Y Z hY hZ
    change ⁅originalCompactRotation r c, (X).action (Y + Z)⁆ = 0
    rw [map_add, lie_add, hY, hZ, add_zero]
  smul_mem' := by
    intro z Y hY
    change ⁅originalCompactRotation r c, (X).action (z • Y)⁆ = 0
    rw [map_smul, lie_smul, hY, smul_zero]
  lie_mem' := by
    intro Y Z hY hZ
    change ⁅originalCompactRotation r c, (X).action ⁅Y, Z⁆⁆ = 0
    rw [LieHom.map_lie, leibniz_lie, hY, hZ, zero_lie, lie_zero, add_zero]

include hB in
theorem originalRotationLeviLie_inclusion_mem (D : AlgebraicGroupLieAlgebra ℂ B) :
    (P).inclusion D ∈ originalRotationLeviLie r c := by
  letI := (X).coaction
  have hn := differential_natural D (originalCompactRotationHom r c hB)
  change ⁅originalCompactRotation r c, (X).action ((P).inclusion D)⁆ = 0
  apply LinearMap.ext
  intro v
  have hv := hn v
  rw [← (X).differential D] at hv
  exact sub_eq_zero.mpr hv.symm

theorem originalRotationLeviLie_atPoint_mem (f : B →ₐ[ℂ] ℂ) (Y : g)
    (hY : Y ∈ originalRotationLeviLie r c) :
    atPoint f (P).adjoint Y ∈ originalRotationLeviLie r c := by
  let p : WithConv (B →ₐ[ℂ] ℂ) := toConv f
  have hs : Function.Surjective (atPoint f (X).coaction) := by
    intro v
    refine ⟨atPoint (p⁻¹).ofConv (X).coaction v, ?_⟩
    change atPoint p.ofConv (X).coaction (atPoint (p⁻¹).ofConv (X).coaction v) = v
    rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
  change ⁅originalCompactRotation r c, (X).action (atPoint f (P).adjoint Y)⁆ = 0
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := hs v
  have hc (v : V) : originalCompactRotation r c (atPoint f (X).coaction v) =
      atPoint f (X).coaction (originalCompactRotation r c v) :=
    (LinearMap.congr_fun (originalCompactRotation_compact_commute r c f).eq v).symm
  have hy (v : V) : originalCompactRotation r c ((X).action Y v) =
      (X).action Y (originalCompactRotation r c v) :=
    sub_eq_zero.mp (LinearMap.congr_fun hY v)
  change originalCompactRotation r c
      ((X).action (atPoint f (P).adjoint Y) (atPoint f (X).coaction w)) -
    (X).action (atPoint f (P).adjoint Y) (originalCompactRotation r c (atPoint f (X).coaction w)) = 0
  rw [← (X).atPoint_action, hc, hy, (X).atPoint_action, hc, sub_self]

def originalRotationLeviSubcomodule :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ B g :=
  subcomoduleOfAlgebraicPoints hB (P).adjoint (originalRotationLeviLie r c).toSubmodule
    (originalRotationLeviLie_atPoint_mem r c)

def originalRotationLeviPair : AlgebraicPair B (originalRotationLeviLie r c) where
  inclusion :=
    { toFun D := ⟨(P).inclusion D, originalRotationLeviLie_inclusion_mem r c hB D⟩
      map_add' D E := Subtype.ext ((P).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((P).inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext ((P).inclusion.map_lie D E) }
  adjoint := letI := (P).adjoint
    (originalRotationLeviSubcomodule r c hB).instComodule

theorem originalRotationLeviPair_adjoint :
    ((originalRotationLeviLie r c).incl.toLinearMap.rTensor B).comp
        (originalRotationLeviPair r c hB).adjoint.coact =
      (P).adjoint.coact.comp (originalRotationLeviLie r c).incl.toLinearMap :=
  letI := (P).adjoint
  (originalRotationLeviSubcomodule r c hB).subtype.map_coact

abbrev originalRotationLeviDefiningModule : PairModule (originalRotationLeviPair r c hB) :=
  PairModule.inflate (originalRotationLeviLie r c).incl rfl
    (originalRotationLeviPair_adjoint r c hB) X

local notation "Y" => originalRotationLeviDefiningModule r c hB

def originalRotationEigenHom (z : ℂ) :
    letI := (X).coaction
    Hom ℂ B V V := by
  letI := (X).coaction
  refine ⟨originalCompactRotation r c - z • LinearMap.id, ?_⟩
  apply colinear_of_algebraicPoints hB
  intro f v
  change originalCompactRotation r c (atPoint f (X).coaction v) - z • atPoint f (X).coaction v =
    atPoint f (X).coaction (originalCompactRotation r c v - z • v)
  have hc : atPoint f (X).coaction (originalCompactRotation r c v) =
      originalCompactRotation r c (atPoint f (X).coaction v) :=
    LinearMap.congr_fun (originalCompactRotation_compact_commute r c f).eq v
  rw [map_sub, map_smul, hc]

theorem originalRotationEigenHom_intertwines (z : ℂ) :
    (Y).Intertwines Y (originalRotationEigenHom r c hB z).toLinearMap := by
  constructor
  · intro Z v
    let v₀ : V := v
    change originalCompactRotation r c ((X).action Z.val v₀) - z • (X).action Z.val v₀ =
      (X).action Z.val (originalCompactRotation r c v₀ - z • v₀)
    rw [map_sub, map_smul]
    have hz := LinearMap.congr_fun Z.property v₀
    change originalCompactRotation r c ((X).action Z.val v₀) -
      (X).action Z.val (originalCompactRotation r c v₀) = 0 at hz
    rw [sub_eq_zero.mp hz]
  · exact (originalRotationEigenHom r c hB z).map_coact.symm

def originalRotationEigenspace (z : ℂ) : (Y).StableSubmodule :=
  PairModule.stableKernel (originalRotationEigenHom_intertwines r c hB z)

theorem mem_originalRotationEigenspace (z : ℂ) (v : V) :
    v ∈ (originalRotationEigenspace r c hB z).carrier ↔
      originalCompactRotation r c v = z • v := by
  change originalCompactRotation r c v - z • v = 0 ↔ _
  exact sub_eq_zero

/-- The original positive eigenspace, with both original compatible actions. -/
abbrev originalRotationEigenspaceModule (z : ℂ) : PairModule (originalRotationLeviPair r c hB) :=
  (originalRotationEigenspace r c hB z).asPairModule

def originalPositiveFactorDefiningModule (p q : ℕ) (a : ℝ) (ha : 0 < a) :=
  originalRotationEigenspaceModule (p + q) (compactFactorSignedLevel p q a)
    (compactFactorAlgebraicPointsSeparate p q a ha) ((a : ℂ) * Complex.I)

end ClassicalFPP.SectionFour
