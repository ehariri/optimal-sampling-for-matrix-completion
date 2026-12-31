import Fast.DuhamelFrobenius
import Fast.DuhamelHull
import Fast.DuhamelTaylor

/-!
# Ordered spectral expansion for matrix completion

* `Duhamel.canonicalJets_taylor` gives one scalar constant for every
  dimension, target, scale and order, in the actual real comparison.
* `Duhamel.canonicalJets_agree` identifies exactly the same jets on
  arbitrary ordered inputs with the complex Fourier coefficients.
* `Duhamel.gevrey_hull` supplies simultaneous finite convex approximations
  by supported words, with no all-identity term.
* The derivative and Frobenius files give the spectral derivative on
  self-adjoint inputs and ideal-norm estimates.
-/
