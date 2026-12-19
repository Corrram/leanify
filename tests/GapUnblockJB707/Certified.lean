import GapUnblockJB707.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB707.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB707 "article.tex" using GapUnblockJB707.Proofs
