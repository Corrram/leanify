import GapUnblockJB314.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB314.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB314 "article.tex" using GapUnblockJB314.Proofs
