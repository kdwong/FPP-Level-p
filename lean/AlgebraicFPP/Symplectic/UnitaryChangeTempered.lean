import AlgebraicFPP.Symplectic.UnitaryChangeRetract
import AlgebraicFPP.Symplectic.UnitaryChangedStandard
import AlgebraicFPP.Symplectic.UnitaryCommutant

/-! The simultaneous tempered intertwiners have the same angular
matrices, multiplicities and commutant on the changed pair. -/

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

open SectionFour

local notation "L₀" => C.matrixCover D
local notation "χ₀" => PairCharacter.trivialOn Q
local notation "T₀" => F.onCover (L₀) (χ₀)
local notation "M₀" => D.matrixCover C
open CategoryTheory

theorem reverse_member {d : UnitaryBlockDatum p q} {Y : Representations.{0} Q}
    (h : (C.changed D).PacketMember d Y) : C.PacketMember d ((M₀).pull Y) := by
  obtain ⟨hi,hs,s,hv,hl⟩ := h
  exact ⟨C.reverse_simple D hi,(C.changed D).change_series C hs,s,hv,
    (C.reverse_lowest D Y _).mp hl⟩

def changed_tempered {d : UnitaryBlockDatum p q} (T : C.TemperedInduction d) :
    (C.changed D).TemperedInduction d where
  image := (L₀).pull T.image
  inclusion Y hY := C.change_inclusion D (T.inclusion ((M₀).pull Y) (C.reverse_member D hY))
  projection Y hY := C.change_projection D (T.projection ((M₀).pull Y) (C.reverse_member D hY))
  retract Y hY := C.change_retract D (T.retract ((M₀).pull Y) (C.reverse_member D hY))
  operator k := ((C.identifies D).equivalence RQ.separates).functor.map (T.operator k)
  generated := C.change_commutant D T.operator T.generated
  multiplicity s hs := C.changed_once D T.image (d.orient s).lowestWeight
    hs.2.2.2.2.2.2 (T.multiplicity s hs)
  reflection := T.reflection
  angular s hs k := by
    obtain ⟨f,hf,hm,he⟩ := T.angular s hs k
    refine ⟨f,hf,?_,he⟩
    rw [C.changed_isotypic D T.image]
    exact hm

end ClassicalFPP.UnitaryMatrixCoordinates
