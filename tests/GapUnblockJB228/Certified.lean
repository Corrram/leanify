import GapUnblockJB228.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB228.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB228 "article.tex" using GapUnblockJB228.Proofs
