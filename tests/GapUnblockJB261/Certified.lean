import GapUnblockJB261.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB261.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB261 "article.tex" using GapUnblockJB261.Proofs
