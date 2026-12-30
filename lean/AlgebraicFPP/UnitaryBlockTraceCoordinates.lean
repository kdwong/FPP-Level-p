import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryBlockRealForm
import AlgebraicFPP.UnitaryBorelSpan
import AlgebraicFPP.Symplectic.SplitBorelReal
import AlgebraicFPP.StarClosedAdjointTrace

/-! Trace coordinates on the compact complement of a split Borel. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

open CompactMultiplicity
local notation "I" => Fin (p+q)
local notation "J" => LieSubalgebra.inclusion Q.borel_le
local notation "K" => Q.leviPair.inclusion.range
local notation "Γ" => Q.blockRealForm

theorem real_borel (x : Q.levi) (hx : x ∈ (J).range) :
    (Γ).lie x ∈ (J).range := by
  obtain ⟨z,rfl⟩ := hx
  let X := (Γ).lie ((J) z)
  have he : X.val ∈ Q.borel := by
    refine (Q.borel_entries X.val).mpr ⟨X.property,?_⟩
    intro i j hij
    exact Q.splitLie_upper z.val z.property i j hij
  exact ⟨⟨X.val,he⟩,rfl⟩

theorem compact_adjoint (X : K) :
    C.lie ((-(Γ).lie X.val : Q.levi).val) = (C.lie X.val.val).conjTranspose := by
  have hX := (Q.compact_levi X.val).mp X.property
  have hc : (C.lie X.val.val).conjTranspose ∈ UnitarySection.compact (UnitarySection.row p q) := by
    intro i j hij
    rw [Matrix.conjTranspose_apply,hX j i (Ne.symm hij),star_zero]
  change C.lie (-(F.conjugation.lie X.val.val)) = _
  rw [map_neg,C.lieConjugation,neg_neg,(compact_signature _).mp hc]

theorem block_adjoint_trace [FiniteDimensional ℂ g] (X : Q.levi) :
    LinearMap.trace ℂ Q.levi (LieAlgebra.ad ℂ Q.levi X) = 0 := by
  let j := C.lie.toLieHom.comp Q.levi.incl
  have hi : Function.Injective j := fun _ _ h ↦ Subtype.ext (C.lie.injective h)
  refine trace_ad_zero_of_star_closed j hi ?_ X
  intro Y
  let Z := C.lie.symm ((C.lie Y.val).conjTranspose)
  have he : C.lie Z = (C.lie Y.val).conjTranspose := C.lie.apply_symm_apply _
  have hZ : Z ∈ Q.levi := by
    apply (Q.levi_entries Z).mpr
    intro i k hik
    rw [he,Matrix.conjTranspose_apply,(Q.levi_entries Y.val).mp Y.property k i
      (Ne.symm hik),star_zero]
  exact ⟨⟨Z,hZ⟩,he⟩

/-- The compact divergence of the upper triangular parabolic on
each inducing block is its adjoint trace. -/
theorem block_trace_coordinates [FiniteDimensional ℂ g] :
    Nonempty (TraceCoordinates Q.leviPair (J).range) := by
  let j := (C.lie.toLieHom.comp Q.levi.incl).comp (K).incl
  have hi : Function.Injective j :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (C.lie.injective h))
  refine traceCoordinates_of_matrix _ _ Q.borel_compact_span Q.block_adjoint_trace
    j.toLinearMap hi (fun X Y ↦ (j.map_lie X Y).trans (Ring.lie_def _ _)) ?_
  intro X
  have hY : -(Γ).lie X.val ∈ K := by
    obtain ⟨T,hT⟩ := X.property
    refine ⟨-(Γ).coordinate.tangent T, ?_⟩
    exact (map_neg Q.leviPair.inclusion _).trans
      (congrArg Neg.neg (((Γ).inclusion T).symm.trans (congrArg (Γ).lie hT)))
  exact ⟨⟨_,hY⟩,Q.compact_adjoint X,fun h ↦ (J).range.neg_mem (Q.real_borel X.val h)⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
