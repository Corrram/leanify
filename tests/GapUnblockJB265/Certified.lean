import GapUnblockJB265.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB265.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB265 "article.tex" using GapUnblockJB265.Proofs
