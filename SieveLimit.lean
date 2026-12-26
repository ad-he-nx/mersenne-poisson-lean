module

public import FactorWindows
public import Papers.arxiv_2311_17231.TheoremTwo
public import PaperLib.NumberTheory.RiemannHypothesis.VonKoch
public import PaperLib.NumberTheory.ClassFieldHecke.CyclotomicRiemannHypothesis

/-!
# The conditional Poisson limit for retained Mersenne indices

The primitive character estimate is the uniform estimate proved in the
Lippmann–McGown formalization. The ordinary prime-count estimate is the
von Koch bound. The cyclotomic implication gives the manuscript's version
for the Dedekind zeta functions of all number fields.
-/

@[expose] public section

open Filter Set ProbabilityTheory MeasureTheory
open scoped Topology BigOperators NNReal

namespace PrimeFactorWindows.Extensions

private theorem M239_analytic_inputs (h : GeneralizedRiemannHypothesis) :
    PrimitivePrimeSumBound ∧ OrdinaryPrimeCountBound := by
  obtain ⟨C,hC,H⟩ := Papers.arxiv_2311_17231.exists_norm_primeCharSum_le_of_grh
  constructor
  · refine ⟨C,hC,?_⟩
    intro m _ χ hprim hnon x hx
    exact H m χ hprim hnon (h m χ) x hx
  · simpa only [OrdinaryPrimeCountBound, li, TauCeti.Real.logIntegral_def] using
      RiemannHypothesis.exists_abs_primeCounting_sub_logIntegral_le_sqrt_mul_log
        (GeneralizedRiemannHypothesis.riemannHypothesis h)

/-- Equation (5) under hypothesis E, uniformly over reduced residue classes. -/
theorem M239_equation_five_ERH (hE : DedekindRiemannHypothesis)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      let X := x n
      let Y := X+shortLength X
      let q := 4*oddWheel (outerCut X)
      let m := (li Y-li X)/(q.totient:ℝ)
      (1/8)*Real.sqrt X*(Real.log X)^3 ≤ m ∧ ∀ c : (ZMod q)ˣ,
        |(primeClassCount q c (primeWindow X Y):ℝ)-m| ≤ C*Real.sqrt X*(Real.log X)^2 := by
  obtain ⟨hs,hg⟩ := M239_analytic_inputs hE.generalizedRiemannHypothesis
  exact M239_equation_five hs hg hx

/-- The probability of each count vector tends to the product of Poisson
point probabilities with means given by the interval lengths. -/
theorem M239_DirichletGRH {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : GeneralizedRiemannHypothesis) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i k => Disjoint (Ioc (a i) (b i)) (Ioc (a k) (b k)))) (q : ι → ℕ) :
    Tendsto (fun x : ℝ => jointFrequency (primeSample x)
      (fun i p => (retainedIndices (outerCut x) p (a i) (b i)).card) q)
      atTop (𝓝 (∏ i,(poissonMeasure (b i-a i).toNNReal).real {q i})) := by
  obtain ⟨hs,hg⟩ := M239_analytic_inputs h
  exact M239_from_prime_bounds hs hg a b ha hab hd q

/-- Joint convergence in total variation under GRH for Dirichlet characters. -/
theorem M239_DirichletGRH_totalVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : GeneralizedRiemannHypothesis) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i k => Disjoint (Ioc (a i) (b i)) (Ioc (a k) (b k)))) :
    Tendsto (fun x : ℝ => (∑' v : ι → ℕ, |jointFrequency (primeSample x)
      (fun i p => (retainedIndices (outerCut x) p (a i) (b i)).card) v -
      ∏ i,(poissonMeasure (b i-a i).toNNReal).real {v i}|)/2) atTop (𝓝 0) :=
  joint_totalVariation_of_atoms _ _ _ (M239_DirichletGRH h a b ha hab hd)

/-- Theorem 3 under hypothesis E on Dedekind zeta functions. -/
theorem M239_Theorem3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hE : DedekindRiemannHypothesis) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i k => Disjoint (Ioc (a i) (b i)) (Ioc (a k) (b k)))) (q : ι → ℕ) :
    Tendsto (fun x : ℝ => jointFrequency (primeSample x)
      (fun i p => (retainedIndices (outerCut x) p (a i) (b i)).card) q)
      atTop (𝓝 (∏ i,(poissonMeasure (b i-a i).toNNReal).real {q i})) :=
  M239_DirichletGRH hE.generalizedRiemannHypothesis a b ha hab hd q

/-- The full count-vector law converges in total variation under E. -/
theorem M239_Theorem3_totalVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hE : DedekindRiemannHypothesis) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i k => Disjoint (Ioc (a i) (b i)) (Ioc (a k) (b k)))) :
    Tendsto (fun x : ℝ => (∑' v : ι → ℕ, |jointFrequency (primeSample x)
      (fun i p => (retainedIndices (outerCut x) p (a i) (b i)).card) v -
      ∏ i,(poissonMeasure (b i-a i).toNNReal).real {v i}|)/2) atTop (𝓝 0) :=
  M239_DirichletGRH_totalVariation hE.generalizedRiemannHypothesis a b ha hab hd

end PrimeFactorWindows.Extensions

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let checked : Array Name := #[``PrimeFactorWindows.Extensions.M239_equation_five_ERH,
    ``PrimeFactorWindows.Extensions.M239_DirichletGRH,
    ``PrimeFactorWindows.Extensions.M239_DirichletGRH_totalVariation,
    ``PrimeFactorWindows.Extensions.M239_Theorem3,
    ``PrimeFactorWindows.Extensions.M239_Theorem3_totalVariation]
  for decl in checked do
    for ax in (← Lean.collectAxioms decl) do
      unless allowed.contains ax do
        throwError m!"{decl} uses unexpected axiom {ax}"
  logInfo m!"M239 analytic dependency audit passed for {checked.size} declarations."

#print axioms PrimeFactorWindows.Extensions.M239_DirichletGRH
#print axioms PrimeFactorWindows.Extensions.M239_DirichletGRH_totalVariation
#print axioms PrimeFactorWindows.Extensions.M239_Theorem3
#print axioms PrimeFactorWindows.Extensions.M239_Theorem3_totalVariation
