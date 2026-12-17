import GapUnblockJA56.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA56.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA56 "article.tex" using GapUnblockJA56.Proofs
