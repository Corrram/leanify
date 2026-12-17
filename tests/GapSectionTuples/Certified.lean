import GapSectionTuples.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSectionTuples.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSectionTuples "article.tex" using GapSectionTuples.Proofs
