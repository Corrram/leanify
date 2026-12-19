import GapUnblockJB398.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB398.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB398 "article.tex" using GapUnblockJB398.Proofs
