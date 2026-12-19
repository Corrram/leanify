import GapCombinatorialWordPatterns.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCombinatorialWordPatterns.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCombinatorialWordPatterns "article.tex" using GapCombinatorialWordPatterns.Proofs
