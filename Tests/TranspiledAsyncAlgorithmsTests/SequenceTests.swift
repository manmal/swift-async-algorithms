import Testing
import TranspiledAsyncAlgorithms

@Suite struct SequenceTests {
  @Test func finishedSequenceIsEmpty() async {
    let elements = await collect(FinishedSequence())
    #expect(elements.isEmpty)
  }

  @Test func singleSequenceEmitsItsElementOnce() async {
    let elements = await collect(AsyncSingleSequence(7))
    #expect(elements == [7])
  }

  @Test func pairwiseEmitsEachElementWithItsPredecessor() async {
    var pairs: [[Int?]] = []
    for await pair in stream([1, 2, 3]).pairwise() { pairs.append([pair.0, pair.1]) }
    #expect(pairs == [[nil, 1], [1, 2], [2, 3]])
  }

  @Test func pairwiseForwardsTheUpstreamError() async {
    let (upstream, continuation) = AsyncThrowingStream.makeStream(of: Int.self)
    continuation.yield(1)
    continuation.finish(throwing: TestError())
    let pairs = UnsafeBox<[[Int?]]>([])
    await #expect(throws: TestError.self) {
      for try await pair in upstream.pairwise() { pairs.value.append([pair.0, pair.1]) }
    }
    #expect(pairs.value == [[nil, 1]])
  }

  @Test func unwrapResultThrowsTheTypedFailure() async {
    let values = UnsafeBox<[Int]>([])
    let source = stream([Result<Int, TestError>.success(1), .failure(TestError()), .success(3)]).unwrapResult()
    let thrown: TestError? = await {
      var iterator = source.makeAsyncIterator()
      do throws(TestError) {
        while let value = try await iterator.next() { values.value.append(value) }
        return nil
      } catch {
        return error
      }
    }()
    #expect(thrown == TestError())
    #expect(values.value == [1])
  }
}
