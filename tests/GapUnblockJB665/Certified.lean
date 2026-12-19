import GapUnblockJB665.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB665.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB665 "article.tex" using GapUnblockJB665.Proofs
