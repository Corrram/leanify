import GapSpectralConnectingSequences.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSpectralConnectingSequences.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSpectralConnectingSequences "article.tex" using GapSpectralConnectingSequences.Proofs
