import GapUnblockJB223.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB223.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB223 "article.tex" using GapUnblockJB223.Proofs
