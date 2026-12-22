import GapUnblockJB728.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB728.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB728 "article.tex" using GapUnblockJB728.Proofs
