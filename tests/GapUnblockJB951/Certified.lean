import GapUnblockJB951.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB951.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB951 "article.tex" using GapUnblockJB951.Proofs
