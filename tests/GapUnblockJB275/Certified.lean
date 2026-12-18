import GapUnblockJB275.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB275.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB275 "article.tex" using GapUnblockJB275.Proofs
