import ClassicalFPP.CompactRealPoints
import LanglandsLean.AlgebraicGroups.ReductiveGroups.RationalSubgroupClosure
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

/-! # Compact groups and their affine Zariski closures -/

noncomputable section

open WithConv Langlands.ReductiveGroups
open scoped TensorProduct

namespace ClassicalFPP.CompactHecke

universe u

/-- The point of the prime spectrum underlying a character with values in the ground field. -/
def evaluationPrime {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (p : A →ₐ[F] F) : PrimeSpectrum A := ⟨RingHom.ker p, RingHom.ker_isPrime p⟩

/-- On a reduced affine algebra, a Zariski-dense family of field-valued points separates
regular functions. -/
theorem separates_of_denseRange {F A J : Type*} [Field F] [CommRing A] [Algebra F A]
    [IsReduced A] (p : J → A →ₐ[F] F) (hd : DenseRange fun j ↦ evaluationPrime (p j))
    (a b : A) (h : ∀ j, p j a = p j b) : a = b := by
  have hz : a - b ∈ PrimeSpectrum.vanishingIdeal (Set.range fun j ↦ evaluationPrime (p j)) := by
    apply (PrimeSpectrum.mem_vanishingIdeal _ _).mpr
    rintro _ ⟨j, rfl⟩
    change p j (a - b) = 0
    rw [map_sub, h j, sub_self]
  rw [← PrimeSpectrum.vanishingIdeal_closure, hd.closure_range,
    PrimeSpectrum.vanishingIdeal_univ, nilradical_eq_zero] at hz
  exact sub_eq_zero.mp hz

variable {K C : Type*} [Group K] [CommRing C] [HopfAlgebra ℂ C]
  (ε : K →* WithConv (C →ₐ[ℂ] ℂ))

/-- The coordinate algebra of the complex Zariski closure of the image of a group of points. -/
abbrev zariskiClosureCoordinates := C ⧸ (rationalSubgroupVanishingHopfIdeal ε.range).toIdeal

private abbrev closureEvaluation (k : K) :=
  rationalSubgroupClosureEvaluation ε.range ⟨ε k, k, rfl⟩

private theorem closureEvaluation_mk (k : K) (a : C) :
    closureEvaluation ε k (Ideal.Quotient.mkₐ ℂ _ a) = (ε k).ofConv a :=
  congrArg (fun f : C →ₐ[ℂ] ℂ ↦ f a)
    (rationalSubgroupClosureEvaluation_comp ε.range ⟨ε k, k, rfl⟩)

/-- Evaluation of the original group on the coordinate algebra of its closure. -/
def zariskiClosurePointHom : K →* WithConv (zariskiClosureCoordinates ε →ₐ[ℂ] ℂ) := by
  let I := (rationalSubgroupVanishingHopfIdeal ε.range).toIdeal
  let q := Bialgebra.Quotient.mkBialgHom (R := ℂ) I
  let m := BialgHom.mapDomain (A := ℂ) q
  have hm : Function.Injective m :=
    BialgHom.mapDomain_injective_of_surjective q (Ideal.Quotient.mkₐ_surjective ℂ I)
  have he (k : K) : m (toConv (closureEvaluation ε k)) = ε k := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    exact closureEvaluation_mk ε k
  refine ⟨⟨fun k ↦ toConv (closureEvaluation ε k), hm ?_⟩, fun k l ↦ hm ?_⟩
  · rw [he, map_one, map_one]
  · rw [map_mul, he, he, he, map_mul]

/-- The compact points separate the regular functions of their complex Zariski closure. -/
theorem zariskiClosurePointHom_separates (a b : zariskiClosureCoordinates ε)
    (hab : ∀ k, (zariskiClosurePointHom ε k).ofConv a =
      (zariskiClosurePointHom ε k).ofConv b) : a = b := by
  obtain ⟨c, hc⟩ := Ideal.Quotient.mkₐ_surjective ℂ
    (rationalSubgroupVanishingHopfIdeal ε.range).toIdeal (a - b)
  apply sub_eq_zero.mp
  rw [← hc, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  change c ∈ rationalSubgroupVanishingIdeal ε.range
  rw [mem_rationalSubgroupVanishingIdeal]
  rintro ⟨_, k, rfl⟩
  exact (closureEvaluation_mk ε k c).symm.trans
    ((congrArg (fun z ↦ closureEvaluation ε k z) hc).trans
      ((map_sub (closureEvaluation ε k) a b).trans (sub_eq_zero.mpr (hab k))))

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Restrict an ambient rational representation to the complex Zariski closure. -/
abbrev zariskiClosureComodule (c : TauCeti.Comodule ℂ C V) :
    TauCeti.Comodule ℂ (zariskiClosureCoordinates ε) V :=
  letI := c
  TauCeti.Comodule.Corestrict (Bialgebra.Quotient.mkBialgHom (R := ℂ)
    (rationalSubgroupVanishingHopfIdeal ε.range).toIdeal).toCoalgHom

/-- Restriction through the complex Zariski closure induces the original group action. -/
theorem zariskiClosure_pointRepresentation (c : TauCeti.Comodule ℂ C V) :
    (RationalComodule.pointRepresentation (zariskiClosureComodule ε c)).comp
        (zariskiClosurePointHom ε) = (RationalComodule.pointRepresentation c).comp ε := by
  let q := Bialgebra.Quotient.mkBialgHom (R := ℂ) (rationalSubgroupVanishingHopfIdeal ε.range).toIdeal
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro v
  change LinearMap.tensorComponent (closureEvaluation ε k).toLinearMap
    (TensorProduct.map LinearMap.id q.toCoalgHom.toLinearMap (c.coact v)) =
    LinearMap.tensorComponent (ε k).ofConv.toLinearMap (c.coact v)
  refine (LinearMap.tensorComponent_map (closureEvaluation ε k).toLinearMap
    (LinearMap.id : V →ₗ[ℂ] V) q.toCoalgHom.toLinearMap (c.coact v)).trans ?_
  have he : (closureEvaluation ε k).toLinearMap.comp q.toLinearMap = (ε k).ofConv.toLinearMap :=
    LinearMap.ext (closureEvaluation_mk ε k)
  exact congrArg (fun f ↦ LinearMap.tensorComponent f (c.coact v)) he

/-- The intertwiners of two restricted group actions are precisely the rational morphisms
between their restrictions to the complex Zariski closure. -/
def zariskiClosure_intertwinerEquiv {U : Type*} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ C U) (d : TauCeti.Comodule ℂ C V) :
    letI := zariskiClosureComodule ε c
    letI := zariskiClosureComodule ε d
    TauCeti.Comodule.Hom ℂ (zariskiClosureCoordinates ε) U V ≃ₗ[ℂ]
      Representation.IntertwiningMap ((RationalComodule.pointRepresentation c).comp ε)
        ((RationalComodule.pointRepresentation d).comp ε) := by
  letI := zariskiClosureComodule ε c
  letI := zariskiClosureComodule ε d
  change TauCeti.Comodule.Hom ℂ (zariskiClosureCoordinates ε) U V ≃ₗ[ℂ] _
  rw [← zariskiClosure_pointRepresentation ε c, ← zariskiClosure_pointRepresentation ε d]
  exact RationalComodule.restrictionHomEquiv (zariskiClosurePointHom ε) (zariskiClosurePointHom_separates ε)
    (zariskiClosureComodule ε c) (zariskiClosureComodule ε d)

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- The complex Zariski closure of any compact group with continuous evaluations is linearly
reductive, including when the compact group is disconnected. -/
theorem isLinearlyReductive_zariskiClosure (hc : ∀ a : C, Continuous fun k ↦ (ε k).ofConv a) :
    RationalComodule.IsLinearlyReductive.{u} (zariskiClosureCoordinates ε) := by
  apply isLinearlyReductive_of_compactPoints (zariskiClosurePointHom ε) _
    (zariskiClosurePointHom_separates ε)
  intro a
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ a
  change Continuous (fun k ↦ closureEvaluation ε k (Ideal.Quotient.mkₐ ℂ _ c))
  simpa only [closureEvaluation_mk] using hc c

end ClassicalFPP.CompactHecke

namespace ClassicalFPP.CompactRealPoints

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj

universe u

variable (A₀ : Type) [CommRing A₀] [HopfAlgebra ℝ A₀]

set_option quotPrecheck false

local notation "X" => Spec (CommRingCat.of A₀)
local notation "K" => points ℝ X ℝ
local notation "χ" => (Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).symm

private local instance pointTopology : TopologicalSpace K := realPointsTopology X
private local instance pointTopologicalGroup : IsTopologicalGroup K := realPoints_isTopologicalGroup (G := X)
private local instance pointT2 : T2Space K := realPoints_t2Space X

/-- The complex Zariski closure of any compact subgroup of the real points is linearly reductive. -/
theorem isLinearlyReductive_zariskiClosure (S : Subgroup K)
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S] :
    RationalComodule.IsLinearlyReductive.{u}
      (CompactHecke.zariskiClosureCoordinates ((pointHom A₀).comp S.subtype)) :=
  CompactHecke.isLinearlyReductive_zariskiClosure _ (continuous_subgroup_evaluation A₀ S)

/-- If the compact subgroup is Zariski dense in the reduced real affine scheme, the entire
complexified coordinate algebra is linearly reductive. -/
theorem isLinearlyReductive_of_zariskiDense [IsReduced A₀] (S : Subgroup K)
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (hd : DenseRange fun p : S ↦ CompactHecke.evaluationPrime (χ (p : K)).ofConv) :
    RationalComodule.IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀) :=
  isLinearlyReductive_of_realSeparation A₀ S
    (CompactHecke.separates_of_denseRange (fun p : S ↦ (χ (p : K)).ofConv) hd)

end ClassicalFPP.CompactRealPoints
