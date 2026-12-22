import GapUnblockJB335.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB335.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB335 "article.tex" using GapUnblockJB335.Proofs
