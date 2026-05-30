-- Root module for the RiemannHypothesis project.
--
-- IMPORTANT: during the refactor this file stays small. It must NOT import
-- everything. Internal modules must never import this root module.
--
-- It imports only the clean, stable foundation (general complex analysis + the
-- real-zeros sign-law engine). For a full integration check, create and build
-- `RiemannHypothesis/All.lean` explicitly; agents should not import `All` unless
-- intentionally running one.

import RiemannHypothesis.Basic
import RiemannHypothesis.ComplexAnalysis.AntiHerglotz
import RiemannHypothesis.ComplexAnalysis.LogDerivative
import RiemannHypothesis.ComplexAnalysis.PoleProbe
import RiemannHypothesis.ComplexAnalysis.RealSymmetry
import RiemannHypothesis.RealZeros.Engine
