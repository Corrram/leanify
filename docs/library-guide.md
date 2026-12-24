# Choosing fields and bundles

## The tree of libraries

Fields are grouped into *bundles*, and bundles into bundles, so that an article can name a
branch of mathematics instead of its fields. The `math` bundle groups seven branches of mathematics. The `types` field is separate.

```latex
\usepackage[vocab=math]{leanify}         % fields in the math bundle (excludes types)
\usepackage[vocab=general]{leanify}      % the same without the copulas: [0,1] is an interval
\usepackage[vocab=analysis]{leanify}     % a realm
\usepackage[vocab=probability]{leanify}  % an area inside a realm
```

```
math
├── analysis                      real analysis
│   ├── realfunctions             real functions: continuity, derivatives, integrals
│   ├── realsets                  sets of real numbers: open, compact, measure
│   ├── calculus                  higher derivatives, Taylor polynomials, arc length, areas
│   ├── series                    summability, sums of series and power series, limits of sequences
│   ├── integration               L^p norms, essential supremum, improper integrals
│   ├── optimization              minimizers, convex conjugates, proximal operators
│   ├── asymptotics               O, o, ~ at infinity; regular variation
│   ├── transforms                Laplace, Mellin, Stieltjes transforms; convolution
│   ├── fourier                   Fourier series, kernels, cosine and sine transforms
│   ├── signals                   pulses, Nyquist rate, decibels, first-order filters
│   ├── dynamics                  iterates, fixed and periodic points
│   ├── functionalequations       Cauchy's and Jensen's equations, subadditivity, homogeneity
│   ├── convexity                 log-, harmonically, s-, h-convex functions; Hermite–Hadamard
│   ├── fractional                Riemann–Liouville, Hadamard, Caputo; Mittag-Leffler
│   ├── summability               Cesàro and Abel summability, sequences
│   ├── functionsequences         pointwise and uniform convergence, equicontinuity
│   ├── odes                      linear, Bernoulli, Riccati, Euler–Cauchy, oscillators
│   ├── epidemics                 reproduction numbers, final sizes, the SIS model
│   ├── populationdynamics        logistic growth, harvesting, Ricker, Lotka–Volterra
│   ├── pharmacokinetics          one-compartment model, clearance, steady state, loading dose
│   ├── variations                actions, Euler–Lagrange equation, minimizers
│   ├── physics
│   │   ├── mechanics             projectiles, pendulums, oscillators, orbits
│   │   ├── waves                 Doppler, harmonics, Snell's law, decibels, lenses
│   │   ├── relativity            Lorentz factor, rapidity, velocity addition, γmc²
│   │   ├── circuits              resistors, RC charging, LC resonance, RLC impedance
│   │   ├── thermodynamics        Carnot efficiency, ideal gases, cooling, Boltzmann factors
│   │   ├── kinetics              reaction orders, half-lives, Arrhenius, Michaelis–Menten, pH
│   │   ├── fluids                Reynolds and Froude numbers, Poiseuille, drag, Stokes
│   │   ├── quantum               particle in a box, oscillator, hydrogen, de Broglie
│   │   ├── materials             stress, moduli, beam deflections, buckling
│   │   ├── astronomy             parallax, magnitudes, Hubble's law, Schwarzschild radius
│   │   ├── electromagnetism      Coulomb's law, fields of wires and solenoids, cyclotrons
│   │   ├── kinematics            constant acceleration, circular motion, collisions
│   │   ├── optics                lensmaker, image distances, gratings, Bragg, Malus
│   │   ├── acoustics             speed of sound, decibels, pipe resonances, reverberation
│   │   ├── music                 piano keys, semitones, cents, commas, MIDI numbers
│   │   ├── crystallography       Miller indices, cubic lattices, packing fractions
│   │   └── orbits                vis-viva, apsides, Hohmann transfers, Hill radius
│   ├── integralequations         Volterra, Fredholm and Abel equations
│   ├── classicalpdes             heat, wave, transport, Laplace, Burgers
│   ├── elementary
│   │   ├── special               gamma, beta, zeta
│   │   ├── hyperbolic, trigonometry
│   │   ├── means                 the classical means of two numbers
│   │   ├── orthogonalpolynomials Legendre, Hermite, Laguerre, Chebyshev
│   │   └── higherfunctions       erf, Bessel, incomplete gamma, Lambert W, Li₂, Fresnel
│   ├── complex                   the complex numbers
│   └── torus                     functions on the torus
├── algebra
│   ├── linearalgebra
│   │   ├── vectors
│   │   ├── matrices
│   │   ├── majorization          majorization of vectors (with vectors)
│   │   └── linearsystems         matrices applied to vectors: Ax, Ax ≤ b (with vectors, matrices)
│   ├── polynomials
│   ├── quadratics                discriminants, roots and Vieta; Cardano's root of a cubic
│   ├── structures                groups, rings, fields, vector spaces, with their elements (also in topology)
│   ├── finitefields              GL_n(F_q), Gaussian binomials, projective spaces
│   └── liealgebras               dimensions, positive roots, Coxeter numbers
├── topology                      topology and geometry
│   ├── realsets                  (also in analysis)
│   ├── structures                topological and metric spaces, ordered sets (also in algebra)
│   ├── topologies                topologies on ℝ: open, compact, Hausdorff, continuous maps
│   ├── metricspaces              metrics on ℝ: balls, Cauchy sequences, completeness (with topologies)
│   ├── geometry                  the Euclidean plane
│   ├── planegeometry             lines, triangle centres, conics (with geometry)
│   ├── triangles                 triangles by their sides, regular polygons
│   ├── solids                    volumes and surface areas, balls in n dimensions
│   ├── polyhedra                 Euler's formula, Platonic solids, dihedral angles
│   ├── sphericalgeometry         central angles, Girard's theorem, caps, solid angles
│   ├── mapprojections            Mercator, Lambert, sinusoidal, stereographic
│   ├── surfaces                  Euler characteristic, genus, Gauss–Bonnet, curvature
│   ├── curves                    curvature, length and area of plane and polar curves
│   └── fractals                  similarity dimensions, Cantor, Koch, Sierpinski, Menger
├── numerics                      numerical mathematics
│   ├── approximation             errors, conditioning, difference quotients, quadrature, interpolation
│   ├── iteration                 Newton's method, fixed-point iteration, orders of convergence
│   ├── odesolvers                initial value problems; Euler, Heun, Runge–Kutta
│   ├── matrixnorms               matrix norms, condition numbers, diagonal dominance (with matrices)
│   ├── descent                   Armijo and Wolfe steps; gradient descent, heavy-ball, proximal point
│   ├── floatingpoint             machine epsilon, unit roundoff, ranges, errors, rounding
│   └── convergence               bisection counts, Richardson and Aitken extrapolation
├── stochastic                    probability and statistics
│   ├── statistics
│   │   ├── probability
│   │   │   ├── randomvariables   random variables: 𝔼, Var, Cov, P(…), independence, distributions
│   │   │   ├── randomvectors     random vectors: AX+b, equality in distribution, independence, characteristic functions (with vectors, matrices, complex)
│   │   │   ├── distributions     distributions on ℕ₀ (Poisson, binomial, geometric, …)
│   │   │   ├── densities         densities on the line
│   │   │   ├── information       entropy and divergences
│   │   │   ├── channels          channel capacities, rate distortion
│   │   │   ├── concentration     tail bounds, sample sizes, sample complexity
│   │   │   ├── classicalprobability birthday, coupon collector, ballot, secretary problems
│   │   │   ├── geometricprobability random distances, triangles, acute triangles (as integrals)
│   │   │   ├── risk              survival, hazard rate, value at risk, expected shortfall
│   │   │   ├── stochasticorders  usual, hazard rate, likelihood ratio, convex orders
│   │   │   ├── markovchains      transition matrices, stationary distributions (with matrixnorms)
│   │   │   ├── branching         Galton–Watson processes, extinction probabilities
│   │   │   ├── randomwalks       gambler's ruin, Brownian hitting probabilities
│   │   │   ├── poissonprocesses  arrivals, waiting times, thinning, compound sums
│   │   │   ├── extremes          GEV and generalized Pareto laws, domains of attraction
│   │   │   ├── populationgenetics Hardy–Weinberg, fixation probabilities, drift
│   │   │   └── betting           implied probabilities, Kelly criterion, margins
│   │   ├── samples               sample mean, variance, order statistics, correlation
│   │   ├── regression            residuals, sums of squares, R², standard errors
│   │   ├── timeseries            autocovariance, moving averages, differences, smoothing
│   │   ├── testing               z- and t-statistics, p-values, quantiles, chi-squared
│   │   ├── bayesian              conjugate posteriors, Bayes' formula
│   │   ├── diagnostictests       predictive values, likelihood ratios, odds ratios
│   │   ├── learning              activations, losses, precision, recall, F1, MCC
│   │   ├── surveysampling        sample sizes, finite population correction, design effects
│   │   ├── variograms            spherical, exponential, Gaussian and power models, nuggets
│   │   └── dependence
│   │       └── copulas           copula families, Spearman's rho, Kendall's tau, Chatterjee's xi
│   │                             (with markov: L², Markov operators; hilbert; unitsquare)
│   ├── finance                   interest, annuities, Black–Scholes
│   ├── fixedincome               bond prices, durations, perpetuities, loans
│   ├── options                   payoffs, forwards, put–call parity, binomial model
│   ├── utility                   expected utility, risk aversion, certainty equivalents
│   ├── economics                 elasticities, production functions, Lorenz curves, Gini
│   ├── macroeconomics            Solow model, Fisher equation, multipliers, Taylor rule
│   ├── games                     two-by-two zero-sum games, values, optimal strategies
│   ├── ratings                   Elo, Bradley–Terry, Pythagorean expectation
│   ├── queues                    M/M/1, Erlang B and C, Pollaczek–Khinchine
│   ├── reliability               series, parallel, k-out-of-n systems; MTTF
│   ├── actuarial                 survival laws, premiums, annuities
│   ├── inventory                 economic order quantity, newsvendor
│   ├── voting                    Hare and Droop quotas, D'Hondt and Webster divisors
│   └── traffic                   Greenshields model, capacity, headway, spacing
├── discrete                      discrete mathematics
│   ├── combinatorics
│   ├── counting                  subsets, maps, surjections, compositions, lattice paths
│   ├── words                     palindromes, necklaces, de Bruijn sequences
│   ├── permutations
│   ├── graphs
│   ├── graphcounts               Cayley's formula, chromatic polynomials, Turán graphs
│   ├── recurrences               progressions, Fibonacci and linear recurrences
│   ├── codes                     binary words, Hamming distance, coding bounds
│   ├── algorithms                comparisons of searching and sorting, Hanoi, master theorem
│   ├── combinatorialgames        nim-sums, Grundy values, Wythoff pairs
│   └── designs                   block designs, Steiner triple systems, finite planes
└── numbertheory
    ├── numbers                   primes, divisibility, parity
    ├── arithmetic                arithmetic functions
    ├── congruences               arithmetic modulo n
    ├── specialnumbers            twin and Fermat primes, perfect powers, figurate numbers
    ├── analyticnumbertheory      von Mangoldt, Chebyshev functions, primes in progressions
    ├── continuedfractions        convergents, badly approximable and Liouville numbers
    ├── digits                    base-b digits, palindromes, digital roots, repunits
    ├── collatz                   the 3n+1 map, stopping times
    ├── cryptography              RSA, discrete logarithms, Diffie–Hellman
    ├── diophantine               Frobenius numbers, sums of two squares, Pythagorean triples
    ├── latticepoints             Gauss's circle problem, visible points, Pick's theorem
    └── calendar                  leap years, month lengths, Zeller's congruence
```

Areas group fields inside a realm (`physics` in `analysis`: `mechanics`, `waves`,
`relativity`, `circuits`, `thermodynamics`, `kinetics`, `fluids`, `quantum`,
`materials`, `astronomy`, `electromagnetism`, `kinematics`, `optics`, `acoustics`, `music`, `crystallography`, `orbits`). A field may sit in two places (`realsets` is in `analysis` and in `topology`); a bundle has
no words of its own, and an article that names one is read exactly as if it had named its
fields. `lake exe glossary --bundles` checks the tree: the bundled fields must be compatible.

One field is in no bundle, by design: [`types`](glossary.md#types) binds a *type* with
Mathlib's classes where `structures` binds a set of elements (`Let $G$ be a group`), so the
two read the same words in different ways. An article is read with it where it names it
(`\usepackage[vocab=types]{leanify}`), and its claims are then stated about every such type
([Types with structure in the core](structures-design.md)).

### Words with a meaning in several fields

Fields can read the same words differently. Inside a bundle this is allowed in one case
only: a notion whose meanings take arguments of different types, as mathematics overloads
its words. `the inverse of $v$` is the inverse of a real function in `realfunctions`, of a
matrix in `matrices` and of a permutation in `permutations`; `the order of $v$` is that of
a group and of a permutation. In a formula or a sentence the type of the argument decides,
as the type of an object decides between adjectives (`$n$ is even`, `$f$ is even`):

```latex
Let $A$ be an invertible $n\times n$ matrix. Then the inverse of $A$ is invertible.
```

A definition `We write $|G|$ for the order of $G$.` names a letter that has no type yet,
so in a bundle with both meanings it says which kind of object it is about, with a noun
before the letter:

```latex
We write $|G|$ for the order of a group $G$.
We write $\operatorname{ord}(\sigma)$ for the order of a permutation $\sigma$.
```

Otherwise Leanify says so and does not read the sentence. `glossary --bundles` lists these
words (`inverse of`, `order of`, `degree of`, `diameter of`, `complement of`, `distance
between … and`, `distance from … to`). Every other phrase has one meaning in each bundle;
where two fields of one area would have clashed, the phrase says what it is about: `the
mean of the density $f$` (in `densities`; `the mean of $p$` is that of a distribution on
ℕ₀), `the infimum of the function $f$` (in `optimization`; `the infimum of $S$` is that of
a set).

### Loading `math`

`math` reads every article that its fields read, with three differences, all printed in
the report:

* **More words are known.** A sentence that used a word of a field the article did not
  name is read now. This is the point of `math`.
* **Letters that a field reserves are that field's.** `special` makes `\Gamma(x)` and
  `\zeta(s)` its functions, `matrices` makes `A^\top` a transpose: an article that uses
  `\zeta` for a number of its own names the realms it needs instead of `math`. (A letter
  that the article defines by a formula, `$C^\top(u,v)\coloneqq C(v,u)$`, stays the
  article's.)
* **`[0,1]` is a type.** `math` contains `unitsquare` (through `stochastic` and `copulas`), with which a
  variable in `[0,1]` is a point of that interval and `\int_0^1` its integral, as copulas
  need. The mathematics is the same, the Lean statements differ. The same holds for
  `stochastic`, `statistics` and `dependence`; an article without copulas loads
  `probability` instead. A property of a function on `[0,1]` (`$f$ is increasing`) is read with
  fewer words there than on `[a,b]`.

`general` has the fields of `math` but those of `dependence`. With it `[0,1]` is an interval like
`[a,b]`. It is the default: an article that names no field is read with `general`, and with
`math` if its text names a copula, a coupling or the unit square (`the unit square`, `[0,1]^2`,
`[0,1]\times[0,1]`). `leanify fields ARTICLE.tex` prints which one it takes.

For an article you certify, name the smallest bundle that reads it: fewer words in the vocabulary
mean fewer phrases that your own definitions could shadow, a faster audit, and a reading that
stays the same when fields are added. `leanify fields` names
the fields an article needs and, when they belong together, their bundle.

### Renamed fields

The field `groups` (finite groups as a type of their own) is now part of `structures`,
where a group is the set of its elements, finite or not; `vocab=groups` loads
`structures`, and an article reads the same with it, except that `the order of` has a
meaning for groups and for their elements, so a `We write` definition names the kind (`We
write $|G|$ for the order of a group $G$`).


The fields `analysis` and `topology` of earlier versions are now `realfunctions` and
`realsets`, and the names `analysis` and `topology` are realms that contain them. An
article that loaded `vocab=analysis` reads the same with the realm (it has more words, no
other meanings); one that wants exactly the old field writes `vocab=realfunctions`. The
bundles `functions` and `realanalysis` are the realm `analysis`.
