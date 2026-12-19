import GapFiniteLocalGeneratorSystems.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteLocalGeneratorSystems.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteLocalGeneratorSystems "article.tex" using GapFiniteLocalGeneratorSystems.Proofs
