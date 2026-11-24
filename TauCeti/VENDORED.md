# Vendored Tau Ceti modules

These Lean modules are copied unchanged from
[TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti), release `v4.36.0`,
commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. Copyright headers are preserved;
the upstream Apache-2.0 license is included as `LICENSE`.

The upstream release is built against Lean `v4.36.0` and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, which is exactly the Mathlib commit
pinned by this project (Lean `v4.36.0`).

The modules are the complete TauCeti import closures (including `public import` lines) of:

- `TauCeti.MeasureTheory.Integral.CalderonZygmund.BoundedMeanOscillation`;
- `TauCeti.Analysis.Fourier.L2Multiplier`;
- `TauCeti.Analysis.PDE.Harnack.Basic`;
- `TauCeti.Analysis.PDE.PoissonIntegral.Ball`;
- `TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison`;
- `TauCeti.Analysis.Complex.BranchLogRoot`.

The vendor contains 142 Lean modules and 41009 lines, including comments and blank lines.
(Upstream `v4.36.0` has moved many Mathlib-style prerequisites into `TauCeti`, so the closure is
much larger than the 41 modules of `v4.35.0`.) The full file list is recorded below.

The upstream package uses Lean's default `autoImplicit=true` and `relaxedAutoImplicit=true`.
This project scopes those options to the `TauCeti` Lake library, preserving the settings
for its own `FourierFrames` library. Upstream additionally sets `warningAsError`, the
Mathlib standard linter set and `longFile` options; these are not applied here.

All modules compile unchanged against this project's pinned Mathlib (`lake build TauCeti`,
0 errors, 0 warnings).

The BMO endpoint theorem assumes an operator already bounded on `L²`, together with an
off-support integral representation and a first-variable Hörmander bound. It controls
`L² ∩ L∞` inputs; it does not itself extend the operator to every BMO function.
The multiplier module supplies `L²` boundedness but does not supply the classical Hilbert
kernel realization. Those bridges belong to the project, rather than these unchanged files.

## Module inventory

- `TauCeti/Algebra/Order/Field/Basic.lean`
- `TauCeti/Algebra/Order/Ring/Abs.lean`
- `TauCeti/Analysis/Calculus/ContDiff/Bounds.lean`
- `TauCeti/Analysis/Calculus/ContDiff/Differentiable.lean`
- `TauCeti/Analysis/Calculus/ContDiff/Homogeneous.lean`
- `TauCeti/Analysis/Calculus/ContDiff/Translation.lean`
- `TauCeti/Analysis/Calculus/Deriv/Second.lean`
- `TauCeti/Analysis/Calculus/DerivativeTest.lean`
- `TauCeti/Analysis/Calculus/FDeriv/Comp.lean`
- `TauCeti/Analysis/Calculus/FDeriv/ConstantDirection.lean`
- `TauCeti/Analysis/Calculus/FDeriv/ContinuousLinearMap.lean`
- `TauCeti/Analysis/Calculus/FDeriv/Equiv.lean`
- `TauCeti/Analysis/Calculus/FDeriv/Norm.lean`
- `TauCeti/Analysis/Calculus/FDeriv/Pi/Basic.lean`
- `TauCeti/Analysis/Calculus/FDeriv/Prod.lean`
- `TauCeti/Analysis/Calculus/Gradient.lean`
- `TauCeti/Analysis/Calculus/IteratedFDeriv/Basic.lean`
- `TauCeti/Analysis/Calculus/IteratedFDeriv/CompContinuousLinearEquiv.lean`
- `TauCeti/Analysis/Calculus/IteratedFDeriv/CompLinear.lean`
- `TauCeti/Analysis/Calculus/IteratedFDeriv/FDerivApply.lean`
- `TauCeti/Analysis/Calculus/IteratedFDeriv/Homogeneous.lean`
- `TauCeti/Analysis/Calculus/IteratedFDeriv/Prod.lean`
- `TauCeti/Analysis/Calculus/LineDeriv/Basic.lean`
- `TauCeti/Analysis/Calculus/ParametricIntegral/Basic.lean`
- `TauCeti/Analysis/Calculus/PeriodicDeriv.lean`
- `TauCeti/Analysis/Calculus/RadialPrimitive.lean`
- `TauCeti/Analysis/Calculus/SecondDerivative.lean`
- `TauCeti/Analysis/Calculus/SegmentIncrement.lean`
- `TauCeti/Analysis/Calculus/Taylor/Basic.lean`
- `TauCeti/Analysis/Calculus/Taylor/Integral.lean`
- `TauCeti/Analysis/Complex/BranchLogRoot.lean`
- `TauCeti/Analysis/Convex/Continuous.lean`
- `TauCeti/Analysis/Convex/Segment.lean`
- `TauCeti/Analysis/Convolution/Young.lean`
- `TauCeti/Analysis/Distribution/DuBoisReymond.lean`
- `TauCeti/Analysis/Distribution/SchwartzSpace/Basic.lean`
- `TauCeti/Analysis/Distribution/SchwartzSpace/Convolution.lean`
- `TauCeti/Analysis/Distribution/SchwartzSpace/Fourier.lean`
- `TauCeti/Analysis/Distribution/TemperateGrowth.lean`
- `TauCeti/Analysis/Distribution/TemperedDistribution/Lp.lean`
- `TauCeti/Analysis/Distribution/TestFunction/LineDeriv.lean`
- `TauCeti/Analysis/Fourier/ChangeOfVariables.lean`
- `TauCeti/Analysis/Fourier/Continuous.lean`
- `TauCeti/Analysis/Fourier/Convolution.lean`
- `TauCeti/Analysis/Fourier/L2Multiplier.lean`
- `TauCeti/Analysis/Fourier/LpSpace.lean`
- `TauCeti/Analysis/InnerProductSpace/CompleteSquare.lean`
- `TauCeti/Analysis/InnerProductSpace/Dual.lean`
- `TauCeti/Analysis/InnerProductSpace/Euclidean/Space.lean`
- `TauCeti/Analysis/InnerProductSpace/Harmonic/Ball.lean`
- `TauCeti/Analysis/InnerProductSpace/Harmonic/Dilation.lean`
- `TauCeti/Analysis/InnerProductSpace/Harmonic/Isometry.lean`
- `TauCeti/Analysis/InnerProductSpace/Harmonic/MeanValue/Basic.lean`
- `TauCeti/Analysis/InnerProductSpace/Laplacian/Basic.lean`
- `TauCeti/Analysis/InnerProductSpace/Laplacian/Comparison.lean`
- `TauCeti/Analysis/InnerProductSpace/Laplacian/LocalExtr.lean`
- `TauCeti/Analysis/InnerProductSpace/Laplacian/MaximumPrinciple.lean`
- `TauCeti/Analysis/InnerProductSpace/Laplacian/ParametricIntegral.lean`
- `TauCeti/Analysis/InnerProductSpace/Laplacian/WeakMaximumPrinciple.lean`
- `TauCeti/Analysis/InnerProductSpace/NormPow.lean`
- `TauCeti/Analysis/InnerProductSpace/Orthonormal/Multilinear.lean`
- `TauCeti/Analysis/InnerProductSpace/Reflection.lean`
- `TauCeti/Analysis/Matrix/EuclideanLin.lean`
- `TauCeti/Analysis/Normed/Lp/PiLp.lean`
- `TauCeti/Analysis/Normed/Module/Ball.lean`
- `TauCeti/Analysis/Normed/Module/Ball/Action.lean`
- `TauCeti/Analysis/Normed/Module/Basic.lean`
- `TauCeti/Analysis/Normed/Module/RCLike/Real.lean`
- `TauCeti/Analysis/Normed/Operator/Basic.lean`
- `TauCeti/Analysis/Normed/Order/PositiveLinearMap.lean`
- `TauCeti/Analysis/PDE/FundamentalSolution/Euclidean/Basic.lean`
- `TauCeti/Analysis/PDE/GreenFunction/Ball.lean`
- `TauCeti/Analysis/PDE/GreenFunction/BoundaryConcentration.lean`
- `TauCeti/Analysis/PDE/Harnack/Basic.lean`
- `TauCeti/Analysis/PDE/PoissonIntegral/Ball.lean`
- `TauCeti/Analysis/Sobolev/WeakDeriv/Basic.lean`
- `TauCeti/Analysis/Sobolev/WeakDeriv/Laplacian.lean`
- `TauCeti/Analysis/SpecialFunctions/Exp/Bounds.lean`
- `TauCeti/Analysis/SpecialFunctions/Exp/Deriv.lean`
- `TauCeti/Analysis/SpecialFunctions/JapaneseBracket/Peetre.lean`
- `TauCeti/Analysis/SpecialFunctions/Log/Deriv.lean`
- `TauCeti/Analysis/SpecialFunctions/Pow/Bounds.lean`
- `TauCeti/Analysis/SpecialFunctions/Pow/Real.lean`
- `TauCeti/Analysis/SpecialFunctions/Sqrt.lean`
- `TauCeti/Analysis/SpecificLimits/DyadicSum.lean`
- `TauCeti/Data/ENNReal/Inv.lean`
- `TauCeti/Geometry/Sphere/LinearIsometry.lean`
- `TauCeti/LinearAlgebra/Multilinear/Basis.lean`
- `TauCeti/MeasureTheory/Constructions/HaarToSphere.lean`
- `TauCeti/MeasureTheory/Function/L1Space/Integrable.lean`
- `TauCeti/MeasureTheory/Function/LocallyIntegrable.lean`
- `TauCeti/MeasureTheory/Function/Lp/Basic.lean`
- `TauCeti/MeasureTheory/Function/Lp/BoundedContinuous.lean`
- `TauCeti/MeasureTheory/Function/Lp/CompMeasurePreservingEquiv.lean`
- `TauCeti/MeasureTheory/Function/Lp/Convolution.lean`
- `TauCeti/MeasureTheory/Function/Lp/Dilation.lean`
- `TauCeti/MeasureTheory/Function/Lp/DominatedConvergence.lean`
- `TauCeti/MeasureTheory/Function/Lp/Exponent.lean`
- `TauCeti/MeasureTheory/Function/Lp/LIntegralRpow.lean`
- `TauCeti/MeasureTheory/Function/Lp/LinearIsometry.lean`
- `TauCeti/MeasureTheory/Function/Lp/Norm.lean`
- `TauCeti/MeasureTheory/Function/Lp/One.lean`
- `TauCeti/MeasureTheory/Function/Lp/Operator/LocalBound.lean`
- `TauCeti/MeasureTheory/Function/Lp/Precomposition.lean`
- `TauCeti/MeasureTheory/Function/Lp/Restriction.lean`
- `TauCeti/MeasureTheory/Function/Lp/Translation.lean`
- `TauCeti/MeasureTheory/Function/LpSeminorm/AddMeasure.lean`
- `TauCeti/MeasureTheory/Function/LpSeminorm/Comp.lean`
- `TauCeti/MeasureTheory/Function/LpSeminorm/CompareExp.lean`
- `TauCeti/MeasureTheory/Function/LpSeminorm/Lintegral.lean`
- `TauCeti/MeasureTheory/Group/Arithmetic.lean`
- `TauCeti/MeasureTheory/Group/Integral.lean`
- `TauCeti/MeasureTheory/Group/Measure.lean`
- `TauCeti/MeasureTheory/Integral/Average.lean`
- `TauCeti/MeasureTheory/Integral/Bochner/Basic.lean`
- `TauCeti/MeasureTheory/Integral/CalderonZygmund/BoundedMeanOscillation.lean`
- `TauCeti/MeasureTheory/Integral/IntegralEqImproper.lean`
- `TauCeti/MeasureTheory/Integral/IntervalIntegral/Basic.lean`
- `TauCeti/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`
- `TauCeti/MeasureTheory/Integral/Lebesgue/DominatedConvergence.lean`
- `TauCeti/MeasureTheory/Integral/MeanInequalities.lean`
- `TauCeti/MeasureTheory/Integral/MinkowskiIntegral.lean`
- `TauCeti/MeasureTheory/Integral/OddSymmetric.lean`
- `TauCeti/MeasureTheory/Integral/SchurTest.lean`
- `TauCeti/MeasureTheory/Measure/AEMeasurable.lean`
- `TauCeti/MeasureTheory/Measure/Haar/NormedSpace.lean`
- `TauCeti/MeasureTheory/Measure/Haar/Unique.lean`
- `TauCeti/MeasureTheory/Measure/OpenPos.lean`
- `TauCeti/MeasureTheory/Measure/Prod.lean`
- `TauCeti/MeasureTheory/Measure/QuasiMeasurePreserving.lean`
- `TauCeti/MeasureTheory/Measure/Typeclasses/Finite.lean`
- `TauCeti/RingTheory/Norm/RCLike.lean`
- `TauCeti/Topology/Algebra/Module/Determinant.lean`
- `TauCeti/Topology/Algebra/Support.lean`
- `TauCeti/Topology/Compactness/Compact.lean`
- `TauCeti/Topology/Compactness/Normed.lean`
- `TauCeti/Topology/Instances/ENNReal.lean`
- `TauCeti/Topology/Instances/Real/TSupport.lean`
- `TauCeti/Topology/MetricSpace/Holder.lean`
- `TauCeti/Topology/MetricSpace/Lebesgue.lean`
- `TauCeti/Topology/Order/Compact.lean`
- `TauCeti/Topology/Separation/InvFunOn.lean`
