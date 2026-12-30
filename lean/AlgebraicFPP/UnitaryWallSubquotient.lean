import AlgebraicFPP.UnitarySeparateOrientation
import AlgebraicFPP.UnitaryPacketEveryInduction
import AlgebraicFPP.UnitaryPacketCardinality
import AlgebraicFPP.UnitaryTemperedSum
import AlgebraicFPP.JointSimpleSubquotients

/-! Simultaneous occurrence of the sum of all the minimum-norm constituents. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2070000
set_option maxRecDepth 4500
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

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- In any one realization of the induction, the direct sum of all
the distinct simple constituents of minimum compact norm is itself
a subquotient. This statement does not require semisimplicity of the
induced module. -/
theorem wallSum_subquotient (std : C.IsStandard) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z) :
    Representations.IsSubquotient (F.wallSum d) (Q.induceBlock Z) := by
  let s := d.wallExtension
  let τ (t : d.Wall → Bool) := F.compactType (d.orient (s t)).lowestWeight
    (d.orient_valid hd (s t)).2.2.2.2.2.2
  have hp (t : d.Wall → Bool) : C.PacketMember d (F.wallModule d t) :=
    wall_packet std hd t
  have ho (t : d.Wall → Bool) : (τ t).Occurs (F.wallModule d t).coaction := by
    obtain ⟨_,h,_⟩ := (std.2.2 _ (d.orient_valid hd (s t))).1
    exact h
  choose N a ha hs hu using fun t : d.Wall → Bool ↦ Q.separate_orientation std.1 hd (s t)
    hZ (hp t).1 (Q.packet_subquotient std.1 hd hZ (hp t)) (ho t)
  refine joint_simple_subquotients N (F.wallModule d) a ha hs (fun t ↦ (hp t).1) τ ho ?_
  intro i j h
  have he := hu j (s i) h
  funext k
  exact (d.wallExtension_apply j k).symm.trans ((congrFun he k).trans
    (d.wallExtension_apply i k))

/-- The representation with the prescribed commuting wall operators
can be chosen independently of all the inducing realizations. It is
a subquotient of each, with exactly the same lowest compact types. -/
theorem common_tempered_image (std : C.IsStandard) (hd : d.IsValid) :
    ∃ T : C.TemperedInduction d,
      ∀ (B D : Type) [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
        (Q : C.BlockInductionCoordinates d B D) (Z : Representations.{0} Q.leviPair),
        Q.IsPrincipalSeries Z →
        Representations.IsSubquotient T.image (Q.induceBlock Z) ∧
        ∀ μ, F.IsLowestOnModule T.image μ ↔ F.IsLowestOnModule (Q.induceBlock Z) μ := by
  obtain ⟨T,hT⟩ := exists_tempered_image std hd
  refine ⟨T,?_⟩
  intro B D _ _ _ _ J Z hZ
  rw [hT]
  have hq := J.wallSum_subquotient std hd hZ
  have hX : C.InInducedSeries d (F.wallSum d) :=
    ⟨B,D,_,_,_,_,J,J.selects_iff_induced.mpr ⟨Z,hZ,hq⟩⟩
  have hl (s : Fin d.length → Bool) :
      F.IsLowestOnModule (F.wallSum d) (d.orient s).lowestWeight :=
    (hX.oriented s).lowest_of_occurs std.1 (d.orient_valid hd s)
      (wallSum_once std hd s).occurs
  refine ⟨hq,fun μ ↦ ?_⟩
  rw [J.full_lowest_iff std.1 hd hZ]
  constructor
  · rintro ⟨hμ,ho,hm⟩
    have h₀ := hl (fun _ ↦ false)
    rw [UnitaryBlockDatum.orient_none] at h₀
    obtain ⟨hν,hνo,_⟩ := h₀
    exact (hX.minimum_type std.1 hd μ hμ ho (hm _ hν hνo)).1
  rintro ⟨s,rfl⟩
  exact hl s

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
