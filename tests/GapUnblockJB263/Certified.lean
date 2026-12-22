import GapUnblockJB263.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB263.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB263 "article.tex" using GapUnblockJB263.Proofs
