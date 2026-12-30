import AlgebraicFPP.SpinKernel
import AlgebraicFPP.Lemma101

/-! The kernel of a double covering acts through one character.
This applies to the rational action before a lowest compact type
or a parabolic has been chosen. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionTen

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}

theorem CentralQuotient.sign {r : J.CompactMap H} (q : CentralQuotient r)
    (z : L) (hz : r.hom z = 1) (hk : ∀ k, r.hom k = 1 → k = 1 ∨ k = z)
    (X : HC.{0} J) (hs : Simple X) :
    (∀ k, r.hom k = 1 → ∀ v, X.obj.compactAction k v = v) ∨
    (∀ v, X.obj.compactAction z v = -v) := by
  have := (HC.simple_iff X).mp hs
  let w : r.hom.ker := ⟨z,hz⟩
  have hw (u : r.hom.ker) : u = 1 ∨ u = w :=
    (hk u.val u.property).imp Subtype.ext Subtype.ext
  exact (q.double_cover w hw X.obj).imp (fun h k h₁ ↦ h ⟨k,h₁⟩) id

end ClassicalFPP.SectionTen

open LieAlgebra
namespace ClassicalFPP.ABPTV.Inflation
open SectionTen RationalComodule WithConv

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} (p : Inflation A B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))

local notation "S" => ambientPresentation (p.upstairs P) hb

theorem kernel_dichotomy (q : CentralQuotient (p.compact ha hb P))
    (z : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) (hz : toConv (z.comp p.pullℂ.toAlgHom) = 1)
    (hk : ∀ k : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ),
      toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 → k = 1 ∨ k = toConv z)
    (X : HC.{0} (ambient (p.upstairs P) hb)) :
    letI := (S)
    (inCoordinates S X).IsIrreducible →
    (∀ k : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ),
      toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 → ∀ v, atPoint k.ofConv (inCoordinates S X).coaction v = v) ∨
      (∀ v, atPoint z (inCoordinates S X).coaction v = -v) := by
  letI := (S)
  intro hi
  have act (k : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ)) (v : X.obj.V) :
      X.obj.compactAction k v = atPoint k.ofConv (inCoordinates S X).coaction v := by
    exact (DFunLike.congr_fun (DFunLike.congr_fun (inCoordinates_compact S X).symm k) v).trans
      ((S).action_apply (inCoordinates S X).coaction k v)
  have ht := SectionTen.CentralQuotient.sign (r := p.compact ha hb P) q
    (toConv z) hz hk X ((simple_iff_irreducible S X).mpr hi)
  exact ht.imp (fun h k h₁ v ↦ (act k v).symm.trans (h k h₁ v))
    (fun h v ↦ (act (toConv z) v).symm.trans (h v))

end ClassicalFPP.ABPTV.Inflation
