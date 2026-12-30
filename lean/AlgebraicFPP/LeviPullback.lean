import AlgebraicFPP.LeviStabilizer
import ClassicalFPP.InjectiveCorestriction

/-! Descent of linear reductivity to the compact Levi below the covering. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open SectionTen RationalComodule WithConv
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {A A' B B' g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing A'] [HopfAlgebra ℝ A']
  [CommRing B] [HopfAlgebra ℂ B] [CommRing B'] [HopfAlgebra ℂ B']
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {P' : CartanPair A' g}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')]
  {ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)} {ha' : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A')}
  {p : (ambient P' ha').CompactMap (ambient P ha)} (c : CentralQuotient p)
  (Q : ProperThetaStableParabolic P B) (Q' : ProperThetaStableParabolic P' B')
  (e : (Q.grading : ℂ ⊗[ℝ] g) = (Q'.grading : ℂ ⊗[ℝ] g))

local notation "r" => pointPullback Q.restriction (F := ℂ)
local notation "s" => pointPullback Q'.restriction (F := ℂ)

section Descent
omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')] in
theorem linearlyReductive_of_injective (f : B →ₐc[ℂ] B')
    (hf : Function.Injective f) (h : IsLinearlyReductive.{0} B') :
    IsLinearlyReductive.{0} B := by
  intro V W _ _ _ _ d d' _ q hq
  let F := corestrictHomEquiv_of_injective f.toCoalgHom hf d d'
  let G := corestrictHomEquiv_of_injective f.toCoalgHom hf d' d
  let _ := corestrictRationalComodule f.toCoalgHom d
  let _ := corestrictRationalComodule f.toCoalgHom d'
  obtain ⟨t,ht⟩ := h V W (F q) hq
  exact ⟨G.symm t,ht⟩

end Descent

include e in
theorem levi_point_iff (x : Points (ℂ ⊗[ℝ] A')) :
    (∃ l : Points B', (s) l = x) ↔ (∃ k : Points B, (r) k = p.hom x) := by
  rw [compact_stabilizer_points Q' ha', compact_stabilizer_points Q ha, ← p.adjoint, e]

include c e in
theorem leviPointCover : ∃ u : Points B' →* Points B, Function.Surjective u ∧
    ∀ x, p.hom ((s) x) = (r) (u x) := by
  have hi : Function.Injective (r) := by
    intro x y h
    apply WithConv.ext
    apply AlgHom.ext
    intro b
    obtain ⟨a,rfl⟩ := Q.restriction_surjective b
    exact congrArg (fun k : Points _ ↦ k.ofConv a) h
  have hv (x : Points B') : ∃ k : Points B, (r) k = p.hom ((s) x) :=
    (levi_point_iff (p := p) Q Q' e _).mp ⟨x,rfl⟩
  choose v hv using hv
  let u : Points B' →* Points B :=
    { toFun := v
      map_one' := hi (by rw [hv, map_one, map_one, map_one])
      map_mul' := fun x y ↦ hi (by rw [hv, map_mul, map_mul, map_mul, hv, hv]) }
  refine ⟨u,?_,fun x ↦ (hv x).symm⟩
  intro y
  obtain ⟨x,hx⟩ := c.surjective ((r) y)
  obtain ⟨z,rfl⟩ := (levi_point_iff (p := p) Q Q' e x).mpr ⟨y,hx.symm⟩
  exact ⟨z, hi ((hv z).trans hx)⟩

include c e in
theorem leviCoordinateInjection : ∃ f : B →ₐc[ℂ] B', Function.Injective f ∧
    ∀ a, f (Q.restriction a) = Q'.restriction (p.coordinate a) := by
  obtain ⟨u,hu,hm⟩ := leviPointCover c Q Q' e
  let _ := finiteType_levi Q
  let _ := finiteType_levi Q'
  have he (l : Points B') (a : ℂ ⊗[ℝ] A) :
      l.ofConv (Q'.restriction (p.coordinate a)) = (u l).ofConv (Q.restriction a) := by
    exact (eval_pull p ((s) l) a).trans (congrArg (fun k : Points _ ↦ k.ofConv a) (hm l))
  obtain ⟨f,hf⟩ := bialgebra_factor Q.restriction Q.restriction_surjective
      (Q'.restriction.comp p.coordinate) (by
    intro a h
    change Q.restriction a = 0 at h
    apply RingHom.mem_ker.mpr
    apply (affine B').separates
    intro l
    change l.ofConv (Q'.restriction (p.coordinate a)) = l.ofConv 0
    rw [he, h, map_zero, map_zero])
  have h (a : ℂ ⊗[ℝ] A) : f (Q.restriction a) = Q'.restriction (p.coordinate a) :=
    DFunLike.congr_fun hf a
  refine ⟨f, ?_, h⟩
  intro x y hxy
  obtain ⟨a,rfl⟩ := Q.restriction_surjective x
  obtain ⟨b,rfl⟩ := Q.restriction_surjective y
  apply (affine B).separates
  intro k
  obtain ⟨l,rfl⟩ := hu k
  exact (he l a).symm.trans ((congrArg l.ofConv
    ((h a).symm.trans (hxy.trans (h b)))).trans (he l b))

include c e in
theorem leviReductiveDown (hb' : IsLinearlyReductive.{0} B') : IsLinearlyReductive.{0} B := by
  obtain ⟨f,hf,_⟩ := leviCoordinateInjection c Q Q' e
  exact linearlyReductive_of_injective f hf hb'

end ClassicalFPP.ABPTV
