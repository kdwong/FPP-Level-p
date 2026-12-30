import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.SectionThreeKnappSteinCocycle

noncomputable section
open CategoryTheory

set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFive

set_option maxHeartbeats 800000 in
/-- A regular sequence of normalized intertwiners is injective on a
rational multiplicity space if each successive operator is injective
there. Apply the forward cocycle theorem of Section 3 after rational
postcomposition. The two endpoint identifications are arbitrary. -/
theorem rationalMultiplicity_injective_of_regular_gallery
    {A g Λ ι : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {S : Λ → ι → Representations.{0} P}
    (F : AlgebraicKnappSteinFamily S) (z : Λ)
    {U : Type} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ A U]
    {n : ℕ} (p : Fin (n + 1) → ι)
    (hreg : ∀ i j, i ≤ j → F.regular z (p i) (p j))
    (hstep : ∀ k : Fin n,
      letI := (S z (p k.castSucc)).coaction
      letI := (S z (p k.succ)).coaction
      Function.Injective (RationalComodule.postcompose (U := U)
        (Representations.toComoduleHom (Representations.morphism_intertwines
          (F.operator z _ _ (hreg k.castSucc k.succ (Nat.le_succ k.val)))))))
    {a b : ι} (ha : p 0 = a) (hb : p (Fin.last n) = b) (h : F.regular z a b) :
    letI := (S z a).coaction
    letI := (S z b).coaction
    Function.Injective (RationalComodule.postcompose (U := U)
      (Representations.toComoduleHom (Representations.morphism_intertwines (F.operator z a b h)))) := by
  subst a b
  letI coaction (a : ι) := (S z a).coaction
  let M (i : Fin (n + 1)) := TauCeti.Comodule.Hom ℂ A U (S z (p i)).V
  letI addGroup (i : Fin (n + 1)) : AddCommGroup (M i) := Module.addCommMonoidToAddCommGroup ℂ
  let post (i j : Fin (n + 1)) (f : S z (p i) ⟶ S z (p j)) : M i →ₗ[ℂ] M j :=
    RationalComodule.postcompose (U := U)
      (Representations.toComoduleHom (Representations.morphism_intertwines f))
  let T (i j : Fin (n + 1)) (hij : i ≤ j) :=
    post i j (F.operator z (p i) (p j) (hreg i j hij))
  refine SectionThree.multiplicityFactor_injective_of_forward_cocycle n (V := M) T ?_ ?_ hstep
  · intro i
    refine (congrArg (post i i) (F.identity z (p i))).trans ?_
    exact LinearMap.ext fun f ↦ TauCeti.Comodule.Hom.ext fun u ↦ rfl
  · intro i j k hij hjk
    refine (congrArg (post i k) (F.cocycle z (p i) (p j) (p k)
      (hreg i j hij) (hreg j k hjk) (hreg i k (hij.trans hjk)))).trans ?_
    exact LinearMap.ext fun f ↦ TauCeti.Comodule.Hom.ext fun u ↦ rfl

end ClassicalFPP.SectionFive
