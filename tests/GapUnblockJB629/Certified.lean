import GapUnblockJB629.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB629.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB629 "article.tex" using GapUnblockJB629.Proofs
