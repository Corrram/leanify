import GapUnblockJB783.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB783.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB783 "article.tex" using GapUnblockJB783.Proofs
