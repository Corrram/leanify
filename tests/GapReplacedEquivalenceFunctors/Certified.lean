import GapReplacedEquivalenceFunctors.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReplacedEquivalenceFunctors.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReplacedEquivalenceFunctors "article.tex" using GapReplacedEquivalenceFunctors.Proofs
