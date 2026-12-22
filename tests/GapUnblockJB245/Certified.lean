import GapUnblockJB245.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB245.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB245 "article.tex" using GapUnblockJB245.Proofs
