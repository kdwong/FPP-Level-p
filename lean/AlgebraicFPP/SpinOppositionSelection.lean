import AlgebraicFPP.SpinPositiveSeries
import AlgebraicFPP.OrdinaryFibreIdentities
import AlgebraicFPP.CartanTwistedSimple
import AlgebraicFPP.Symplectic.InducedLowestProjection
import ClassicalFPP.ProductRationalOccurrences

/-! The selected quotient and the change of tempered label in odd split signature. -/
noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A)
  {c ε δ : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
  {X : HC.{0} ρP.pair} {μ : CompactType A}
  {S : Ray → Representations.{0} P.pairCoordinates}


open private lowest_on_summand from AlgebraicFPP.Symplectic.InducedLowestProjection

open Representations

private theorem twisted_surjection (C : CartanEquivariant P)
    {U Y : Representations.{0} P.pairCoordinates}
    (f : U ⟶ Y) (hf : Function.Surjective (linearMap f)) :
    ∃ q : twisted C U ⟶ twisted C Y, Function.Surjective (linearMap q) := by
  refine ⟨ofMap (X := twisted C U) (Y := twisted C Y) (linearMap (X := U) (Y := Y) f)
    ⟨fun x ↦ (morphism_intertwines f).1 ((complexificationLieEquiv P.theta) x), ?_⟩,hf⟩
  rw [twisted_coact,twisted_coact]
  exact (morphism_intertwines f).2

/-- Cartan conjugacy of standard modules descends to their simple
quotients by equality of the kernels of the two quotient maps. -/
theorem twisted_standard_image (C : CartanEquivariant P)
    {D : CompactWeightData P} {U V U' V' : Representations.{0} P.pairCoordinates}
    {a : U ⟶ V} {b : U' ⟶ V'}
    (ha : SectionThree.PositiveLanglandsImage D a)
    (hb : SectionThree.PositiveLanglandsImage D b)
    (e : twisted C U ≅ U') :
    Nonempty (twisted C (intertwinerImage a) ≅ intertwinerImage b) := by
  obtain ⟨q,hf⟩ := twisted_surjection C (intertwinerToImage a) (intertwinerToImage_surjective a)
  have he : Function.Surjective (linearMap e.inv) :=
    (show Function.RightInverse (linearMap e.hom) (linearMap e.inv) from
      fun v ↦ LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) v).surjective
  have hq : Function.Surjective (linearMap (e.inv ≫ q)) :=
    hf.comp he
  obtain ⟨i,_⟩ := exists_quotientIso_of_ker_eq (intertwinerToImage b) (e.inv ≫ q)
    (intertwinerToImage_surjective b) hq ((ker_intertwinerToImage b).trans
      (hb.uniqueKernel _ hq (twisted_irreducible C _ ha.irreducible)))
  exact ⟨i.symm⟩

/-- In the compact decomposition on the fixed face, Langlands
uniqueness is needed only at the initial parameter. The identification
of the quotient with any prescribed simple constituent containing the
type follows from the ordinary image theorem and multiplicity one. -/
theorem oddOpposition_of_standard_images
    (D : CompactWeightData P) (hl : D.IsLowest (S origin).coaction μ)
    (hmotion : LineMotion 0 x I)
    (C : CartanEquivariant P)
    {ι Λ : Type} [Fintype ι] [DecidableEq ι]
    (T W : Ray → ι → Representations.{0} P.pairCoordinates)
    (j : ∀ t i, T t i ⟶ S t) (p : ∀ t i, S t ⟶ T t i)
    (hj : ∀ t i, j t i ≫ p t i = 𝟙 (T t i))
    (dec : (compactAt K.complexPoints (S origin)).Equiv
      (Representation.directSum (fun i ↦ compactAt K.complexPoints (T origin i))))
    (tr : ∀ t : Ray, SameFace x (move I x t.val) → ∀ i,
      (compactAt K.complexPoints (T t i)).Equiv (compactAt K.complexPoints (T origin i)))
    (l : ι → Λ) (change : Fin c → Λ → Λ)
    (Q : Ray → Λ → Representations.{0} P.pairCoordinates)
    (a : ∀ t i, T t i ⟶ W t i)
    (himage : ∀ t i, SectionThree.PositiveLanglandsImage D (a t i))
    (hQ : ∀ t i, Nonempty (Representations.intertwinerImage (a t i) ≅ Q t (l i)))
    (hu : ∀ u v, Nonempty (Q origin u ≅ Q origin v) → u = v)
    (hn : ∀ (t : Ray) (k : Fin c), SameFace x (move I x t.val) →
      (∀ i, move I x t.val k ≤ move I x t.val i) →
      opposition k (move I x t.val) = move I x t.val → ∀ u,
      Nonempty (twisted C (Q t u) ≅ Q t (change k u))) :
    OddOpposition (P := P) K x I ε δ X μ S := by
  intro J _ hs hsub hμ hm _ _
  refine ⟨{ compat := C
            ι := ι
            V := fun t i ↦ (T t i).V
            summand := fun t i ↦ compactAt K.complexPoints (T t i)
            decomposition := dec
            transport := tr
            Label := Λ
            label := l
            change := change
            quotient := Q
            selected := ?_
            uniqueness := hu
            natural := hn }⟩
  intro t i ho
  have hocc := (compactType_occurs_iff_point_occurs K.complexPoints K.separating μ
    (T t i).coaction).mpr ho
  have he := tr t ⟨(hmotion.same_face t.property).1,(hmotion.same_face t.property).2.1⟩ i
  have heq (τ : CompactType A) := SectionThree.compact_occurs_of_fibre_equiv
    K (T t i) (T origin i) τ he
  obtain ⟨_,w,hw,hmin₀⟩ := lowest_on_summand (j origin i) (p origin i) (hj origin i)
    hl ((heq μ).mp hocc)
  have hmin : D.IsLowest (T t i).coaction μ :=
    ⟨hocc,w,hw,fun τ v hτ hv ↦ hmin₀ τ v ((heq τ).mp hτ) hv⟩
  have hleft : Function.LeftInverse (Representations.linearMap (p t i))
      (Representations.linearMap (j t i)) :=
    fun v ↦ LinearMap.congr_fun (congrArg Representations.linearMap (hj t i)) v
  have him : Representations.IsSubquotient (Representations.intertwinerImage (a t i)) (S t) :=
    ⟨T t i, j t i, Representations.intertwinerToImage (a t i),
      hleft.injective, Representations.intertwinerToImage_surjective _⟩
  obtain ⟨e⟩ := Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    ρP.separates K.linearlyReductive ((ABPTV.inCoordinates_simple ρP (J t)).mp (hs t))
    (himage t i).irreducible (hsub t) him μ.action μ.simple.2
    (hμ t) ((himage t i).retainsLowest μ hmin) (hm t)
  obtain ⟨f⟩ := hQ t i
  exact ⟨e ≪≫ f⟩

/-- Opposition for an ordinary family whose standard modules transform
under the change of tempered datum. No equivariance of the long
operators, or of the resulting simple quotients, is required. -/
theorem oddOpposition_of_standard_modules
    (D : CompactWeightData P) (hl : D.IsLowest (S origin).coaction μ)
    (hmotion : LineMotion 0 x I)
    (C : CartanEquivariant P)
    {ι Λ : Type} [Fintype ι] [DecidableEq ι]
    (l : ι → Λ) (change : Fin c → Λ → Λ)
    (T W : Ray → Λ → Representations.{0} P.pairCoordinates)
    (j : ∀ t i, T t (l i) ⟶ S t) (p : ∀ t i, S t ⟶ T t (l i))
    (hj : ∀ t i, j t i ≫ p t i = 𝟙 (T t (l i)))
    (dec : (compactAt K.complexPoints (S origin)).Equiv
      (Representation.directSum (fun i ↦ compactAt K.complexPoints (T origin (l i)))))
    (tr : ∀ t : Ray, SameFace x (move I x t.val) → ∀ i,
      (compactAt K.complexPoints (T t (l i))).Equiv (compactAt K.complexPoints (T origin (l i))))
    (a : ∀ t u, T t u ⟶ W t u)
    (himage : ∀ t u, SectionThree.PositiveLanglandsImage D (a t u))
    (hu : ∀ u v, Nonempty (intertwinerImage (a origin u) ≅ intertwinerImage (a origin v)) → u = v)
    (hn : ∀ (t : Ray) (k : Fin c), SameFace x (move I x t.val) →
      (∀ i, move I x t.val k ≤ move I x t.val i) →
      opposition k (move I x t.val) = move I x t.val → ∀ u,
      Nonempty (twisted C (T t u) ≅ T t (change k u))) :
    OddOpposition (P := P) K x I ε δ X μ S := by
  refine oddOpposition_of_standard_images K D hl hmotion C (fun t i ↦ T t (l i))
    (fun t i ↦ W t (l i)) j p hj dec tr l change
    (fun t u ↦ intertwinerImage (a t u)) (fun t i ↦ a t (l i))
    (fun t i ↦ himage t (l i)) (fun _ _ ↦ ⟨Iso.refl _⟩) hu ?_
  intro t k hf hk ho u
  obtain ⟨e⟩ := hn t k hf hk ho u
  exact twisted_standard_image C (himage t u) (himage t (change k u)) e

#print axioms oddOpposition_of_standard_modules
end ClassicalFPP.SectionSeven
