import GapVectorPartialMapping.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapVectorPartialMapping.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapVectorPartialMapping "article.tex" using GapVectorPartialMapping.Proofs
