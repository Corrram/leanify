import GapUnblockJB190.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB190.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB190 "article.tex" using GapUnblockJB190.Proofs
