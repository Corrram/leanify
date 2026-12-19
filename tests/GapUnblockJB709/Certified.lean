import GapUnblockJB709.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB709.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB709 "article.tex" using GapUnblockJB709.Proofs
