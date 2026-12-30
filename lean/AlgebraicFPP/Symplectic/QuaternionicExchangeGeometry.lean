import AlgebraicFPP.Symplectic.CoordinateCompactType
import AlgebraicFPP.Symplectic.QuaternionicRowChamber
import ClassicalFPP.SectionFiveLeviFactors

/-! An isomorphism of the two real pairs matching all compact axes. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private theorem permuted_cartan_vector
    {ι κ V W : Type} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W)
    (e : ι → κ) (he : Function.Bijective e) (f : V ≃ₗ[ℂ] W) (hf : ∀ i, f (b i) = c (e i))
    (v : V) (w : W) (hc : ∀ i, b.repr v i = c.repr w (e i)) : f v = w := by
  have h := congrArg f (b.sum_repr v)
  rw [map_sum] at h
  refine h.symm.trans (Eq.trans ?_ (c.sum_repr w))
  refine Fintype.sum_of_injective e he.1 _ _ ?_ ?_
  · intro k hk
    exact (hk (he.2 k)).elim
  · intro i
    exact (map_smul f (b.repr v i) (b i)).trans
      (congrArg₂ (fun a : ℂ ↦ fun x : W ↦ a • x) (hc i) (hf i))

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
local notation "B[" r "," t "]" => originalQuaternionicCompactCartanBasis r t
local notation "W[" r "," t "]" => Module.Dual ℂ (originalQuaternionicCompactCartan r t)
open WithConv ClassicalFPP.RationalComodule
private local instance (r t : ℕ) : CommRing K[r,t] := inferInstance
private local instance (r t : ℕ) : HopfAlgebra ℝ K[r,t] := inferInstance

variable {p q r t : ℕ}

open ClassicalFPP.SectionTen

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "G[" r "," t "]" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))
local notation "A[" r "," t "]" => ℂ ⊗[ℝ] K[r,t]
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q} {b : Bool}

/-- The defining identities for a change in the order of the two
symplectic rows. These identities involve the pairs and their Cartan
coordinates alone. -/
structure AxisIsomorphism (e : Fin r ⊕ Fin t → Fin p ⊕ Fin q) where
  coordinate : (A[p,q]) ≃ₐc[ℂ] (A[r,t])
  lie : (G[r,t]) ≃ₗ⁅ℂ⁆ (G[p,q])
  full : Identifies (P[p,q]).pairCoordinates (P[r,t]).pairCoordinates coordinate lie
  realLie : ∀ x, lie ((quaternionicRealStructure r t).lie x) =
    (quaternionicRealStructure p q).lie (lie x)
  realGroup : ∀ x, coordinate ((quaternionicRealStructure p q).coordinate.equiv x) =
    (quaternionicRealStructure r t).coordinate.equiv (coordinate x)
  entry : ∀ (x : G[r,t]) i j,
    (quaternionicSymplecticComplexification (signaturePlaneSign (Fin p) (Fin q))
      (signaturePlaneSign_square _ _) (lie x)).val (.inl (e i)) (.inl (e j)) =
    (quaternionicSymplecticComplexification (signaturePlaneSign (Fin r) (Fin t))
      (signaturePlaneSign_square _ _) x).val (.inl i) (.inl j)
  axis : ∀ i, lie (B[r,t] i).val.val = (B[p,q] (e i)).val.val

namespace AxisIsomorphism

variable (d : AxisIsomorphism e) (h : Function.Bijective e)

/-- The Cartan map sends the coordinate basis to the permuted basis. -/
def cartan (h : Function.Bijective e) :
    (originalQuaternionicCompactCartan r t) ≃ₗ[ℂ] (originalQuaternionicCompactCartan p q) :=
  (B[r,t]).equiv (B[p,q]) (Equiv.ofBijective e h)

theorem cartan_axis (i) : cartan h (B[r,t] i) = B[p,q] (e i) := by
  rw [cartan,Module.Basis.equiv_apply] <;> rfl

theorem on_cartan (T : originalQuaternionicCompactCartan r t) :
    d.full.compactLie T.val = (cartan h T).val := by
  let l := d.full.compactLie.toLinearEquiv.toLinearMap.comp
    (originalQuaternionicCompactCartan r t).incl.toLinearMap
  let s := (originalQuaternionicCompactCartan p q).incl.toLinearMap.comp (cartan h).toLinearMap
  have eq : l = s := by
    apply (B[r,t]).ext
    intro i
    change d.full.compactLie (B[r,t] i).val = (cartan h (B[r,t] i)).val
    rw [cartan_axis]
    exact Subtype.ext (d.axis i)
  exact LinearMap.congr_fun eq T

include h in
theorem map_cartan :
    (D[r,t]).h.map d.full.compactLie.toLieHom = (D[p,q]).h := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (d.on_cartan h ⟨x,hx⟩).symm ▸ (cartan h ⟨x,hx⟩).property
  · intro y hy
    obtain ⟨z,hz⟩ := (cartan h).surjective ⟨y,hy⟩
    exact ⟨z.val,z.property,(d.on_cartan h z).trans (congrArg Subtype.val hz)⟩

theorem diagonal (a : Fin p ⊕ Fin q → ℝ) :
    cartan h (LowerAxes.compact_diagonal (a ∘ e)) = LowerAxes.compact_diagonal a :=
  permuted_cartan_vector (B[r,t]) (B[p,q]) e h (cartan h) (cartan_axis h)
    (LowerAxes.compact_diagonal (a ∘ e)) (LowerAxes.compact_diagonal a)
    (fun i ↦ (LowerAxes.compact_diagonal_coordinates (a ∘ e) i).trans
      (LowerAxes.compact_diagonal_coordinates a (e i)).symm)

end AxisIsomorphism
end ClassicalFPP.SectionFive
