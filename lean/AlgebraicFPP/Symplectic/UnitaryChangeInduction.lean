import AlgebraicFPP.Symplectic.UnitaryChangeNormalization
import AlgebraicFPP.Symplectic.UnitaryChangePrincipal
import AlgebraicFPP.Symplectic.DerivedPull
import AlgebraicFPP.Symplectic.BlockCoordinateProjection
import AlgebraicFPP.Symplectic.UnitaryInducingOrientations

/-! The specified induced series and its subquotients under a change
of the unitary pair. Both stages use their original adjunctions. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [RP : P.Presentation]
    {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [RQ : Q.Presentation]
    {p q : ℕ} {F : UnitarySignatureContext P p q} {G : UnitarySignatureContext Q p q}
    (C : UnitaryMatrixCoordinates F) (D : UnitaryMatrixCoordinates G)

local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B
local notation "φ" => C.compact.coordinateChange D.compact
local notation "j₀" => D.lie.trans C.lie.symm


namespace BlockInductionCoordinates

variable {C} {d : UnitaryBlockDatum p q} {S T : Type}
    [CommRing S] [HopfAlgebra ℂ S] [CommRing T] [HopfAlgebra ℂ T]
    (U : C.BlockInductionCoordinates d S T)

local notation "e₁" => restrictEquiv (j₀) U.parabolic
local notation "e₂" => restrictEquiv (j₀) U.levi
local notation "e₃" => restrictEquiv (j₀) U.radical
local notation "e₄" => restrictEquiv (j₀) U.borel
local notation "σ₀" => U.restriction.comp (φ).symm.toBialgHom
local notation "U₁" => U.changeBlock D
local notation "i₀" => U.ambientPair.inLie_identifies (j₀)
local notation "i₁" => U.parabolicPair.inLie_identifies (e₁)
local notation "i₂" => U.leviPair.inLie_identifies (e₂)
local notation "i₃" => U.splitLeviPair.inLie_identifies (e₂)
local notation "i₄" => U.borelPair.inLie_identifies (e₄)
local notation "hS" => U.ambientPairPresentation.separates
local notation "hT" => U.splitLeviPairPresentation.separates

theorem change_cohomological {Z : Representations.{0} U.leviPair}
    {Y : Representations.{0} P} (hy : U.IsCohomologicallyInduced Z Y) :
    (U₁).IsCohomologicallyInduced ((i₂).pull (hS) Z) ((C.identifies D).pull RQ.separates Y) := by
  obtain ⟨W,M,hw,hm,hd⟩ := hy
  refine ⟨(i₁).pull (hS) W,(i₀).pull (hS) M,U.change_normalized D hw,?_,?_⟩
  · exact (i₀).coinduced (hS) (i₁) U.parabolic.incl (U₁).parabolic.incl (fun _ ↦ rfl) hm
  · exact (C.identifies D).pull_derived RQ.separates U.compactRestriction
      (U₁).compactRestriction (BialgEquiv.refl ℂ S) (U.restriction_square D) (i₀) (hS) hd

theorem change_selects {X : Representations.{0} P} (hx : U.Selects X) :
    (U₁).Selects ((C.identifies D).pull RQ.separates X) := by
  obtain ⟨Z,Y,N,i,f,hz,hy,hi,hf,hmi,hef⟩ := hx
  let u := C.identifies D
  exact ⟨(i₂).pull (hS) Z,u.pull RQ.separates Y,u.pull RQ.separates N,i,f,
    U.change_principal D hz,U.change_cohomological D hy,
    u.pull_counit RQ.separates u LieHom.id LieHom.id (fun _ ↦ rfl) i hi,
    u.pull_counit RQ.separates u LieHom.id LieHom.id (fun _ ↦ rfl) f hf,hmi,hef⟩

end BlockInductionCoordinates

theorem change_series {d : UnitaryBlockDatum p q} {X : Representations.{0} P}
    (hx : C.InInducedSeries d X) :
    D.InInducedSeries d ((C.matrixCover D).pull X) := by
  obtain ⟨S,T,hS,hT,hs,ht,U,hu⟩ := hx
  letI := hS
  letI := hT
  letI := hs
  letI := ht
  exact ⟨S,T,hS,hT,hs,ht,U.changeBlock D,U.change_selects D hu⟩

end ClassicalFPP.UnitaryMatrixCoordinates
